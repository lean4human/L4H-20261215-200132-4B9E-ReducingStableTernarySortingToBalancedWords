import Target
import Mathlib.Data.List.GetD
import Mathlib.Tactic

/-!
Reduction of stable ternary sorting to balanced words.
For a word `x` of length `n` let `m` be a power of two with `n ≤ m < 2 * n`. Append to `x` a copy
in which twos become zeros and all other symbols become twos, then `m - n` zeros and `m - n` twos.
The new word has length `2 * m` and exactly `m` twos. Its stable sort starts with the retained
symbols of `x`, followed by zeros. A second run on the word in which the retained symbols of `x`
are replaced by ones shows how far the retained symbols reach.
-/

abbrev W := List (Fin 3)
abbrev G := (Fin 3 → Fin 3 → Fin 3) × ℕ × ℕ

/-- All wire values after the gates `gs` on input `x`. -/
def ext (gs : List G) (x : W) : W :=
  gs.foldl (fun w g => w ++ [g.1 (w.getD g.2.1 0) (w.getD g.2.2 0)]) x

theorem ext_append (gs hs : List G) (x : W) : ext (gs ++ hs) x = ext hs (ext gs x) :=
  List.foldl_append

theorem ext_tail (gs : List G) : ∀ x, ∃ t, ext gs x = x ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => exact fun x => ⟨[], by simp [ext], rfl⟩
  | cons g gs ih =>
    intro x
    obtain ⟨t, ht, hl⟩ := ih (x ++ [g.1 (x.getD g.2.1 0) (x.getD g.2.2 0)])
    refine ⟨g.1 (x.getD g.2.1 0) (x.getD g.2.2 0) :: t, ?_, by simp [hl]⟩
    change ext gs (x ++ [g.1 (x.getD g.2.1 0) (x.getD g.2.2 0)]) = _
    rw [ht]
    simp

theorem ext_length (gs : List G) (x : W) : (ext gs x).length = x.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := ext_tail gs x
  rw [ht, List.length_append, hl]

/-- Some wire carries the function `f` on all inputs of length `n` that satisfy `P`. -/
def Has (n : ℕ) (P : W → Prop) (gs : List G) (f : W → Fin 3) : Prop :=
  ∃ j < n + gs.length, ∀ x : W, x.length = n → P x → (ext gs x).getD j 0 = f x

/-- `hs` extends `gs` by at most `k` gates. -/
def Reach (gs : List G) (k : ℕ) (hs : List G) : Prop := ∃ t, hs = gs ++ t ∧ t.length ≤ k

theorem Reach.refl (gs : List G) (k : ℕ) : Reach gs k gs := ⟨[], by simp, by simp⟩

theorem Reach.trans {a b c : List G} {k l : ℕ} (h : Reach a k b) (h' : Reach b l c) :
    Reach a (k + l) c := by
  obtain ⟨s, rfl, hs⟩ := h
  obtain ⟨t, rfl, ht⟩ := h'
  exact ⟨s ++ t, by simp, by simp; omega⟩

theorem Reach.le {a b : List G} {k l : ℕ} (h : Reach a k b) (hl : k ≤ l) : Reach a l b := by
  obtain ⟨s, rfl, hs⟩ := h
  exact ⟨s, rfl, hs.trans hl⟩

variable {n : ℕ} {P : W → Prop}

theorem Has.mono {gs hs : List G} {k : ℕ} {f : W → Fin 3} (h : Has n P gs f)
    (r : Reach gs k hs) : Has n P hs f := by
  obtain ⟨t, rfl, -⟩ := r
  obtain ⟨j, hj, h⟩ := h
  refine ⟨j, by simp; omega, fun x hx hp => ?_⟩
  obtain ⟨u, hu, -⟩ := ext_tail t (ext gs x)
  rw [ext_append, hu, List.getD_append _ _ _ _ (by rw [ext_length, hx]; exact hj)]
  exact h x hx hp

theorem Has.congr {gs : List G} {f g : W → Fin 3} (h : Has n P gs f)
    (e : ∀ x : W, x.length = n → P x → f x = g x) : Has n P gs g := by
  obtain ⟨j, hj, h⟩ := h
  exact ⟨j, hj, fun x hx hp => (h x hx hp).trans (e x hx hp)⟩

/-- One more gate. -/
theorem gate {gs : List G} {f g : W → Fin 3} (op : Fin 3 → Fin 3 → Fin 3) (hf : Has n P gs f)
    (hg : Has n P gs g) : ∃ hs, Reach gs 1 hs ∧ Has n P hs (fun x => op (f x) (g x)) := by
  obtain ⟨i, -, hf⟩ := hf
  obtain ⟨j, -, hg⟩ := hg
  refine ⟨gs ++ [(op, i, j)], ⟨_, rfl, le_rfl⟩, n + gs.length, by simp, fun x hx hp => ?_⟩
  rw [ext_append]
  change (ext gs x ++ [op ((ext gs x).getD i 0) ((ext gs x).getD j 0)]).getD _ 0 = _
  rw [hf x hx hp, hg x hx hp, List.getD_append_right _ _ _ _ (by rw [ext_length, hx]),
    ext_length, hx]
  simp

/-- Produce several functions one after another. -/
theorem many {gs : List G} (F : ℕ → W → Fin 3) (k N : ℕ)
    (H : ∀ K hs, Reach gs K hs → ∀ i < N, ∃ hs', Reach hs k hs' ∧ Has n P hs' (F i)) :
    ∃ hs, Reach gs (N * k) hs ∧ ∀ i < N, Has n P hs (F i) := by
  induction N with
  | zero => exact ⟨gs, Reach.refl _ _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ N ih =>
    obtain ⟨hs, r, h⟩ := ih fun K hs r i hi => H K hs r i (by omega)
    obtain ⟨hs', r', h'⟩ := H _ hs r N (by omega)
    refine ⟨hs', (r.trans r').le (by rw [Nat.succ_mul]), fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact (h i hi).mono r'
    · exact h'

/-- A linear bound in terms of `Reach` gives a family of circuits. -/
theorem small_of_reach {f : W → W} (hlen : ∀ x, (f x).length = x.length) (c : ℕ)
    (H : ∀ n, 0 < n → ∀ gs : List G, (∀ i < n, Has n P gs fun x => x.getD i 0) →
      ∃ hs, Reach gs (c * n) hs ∧ ∀ i < n, Has n P hs fun x => (f x).getD i 0) :
    small474 P f := by
  refine ⟨c, fun n => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨[], [], by simp, rfl, fun x hx _ => ?_⟩
    have : f x = [] := List.eq_nil_of_length_eq_zero (by rw [hlen, hx])
    rw [this]
    rfl
  obtain ⟨hs, ⟨t, e, ht⟩, h⟩ := H n hn [] fun i hi => ⟨i, by simpa using hi, fun _ _ _ => rfl⟩
  have hl : hs.length ≤ c * n := by rw [e]; simpa using ht
  choose w _ hw using h
  refine ⟨hs, List.ofFn fun i : Fin n => w i i.2, hl, by simp,
    fun x hx hp => ?_⟩
  change (List.ofFn fun i : Fin n => w i i.2).map (fun j => (ext hs x).getD j 0) = f x
  apply List.ext_getElem
  · simp [hlen, hx]
  · intro i h1 h2
    have hi : i < n := by simpa using h1
    have : (ext hs x).getD (w i hi) 0 = (f x).getD i 0 := hw i hi x hx hp
    rw [List.getD_eq_getElem _ _ h2] at this
    simpa using this

/-- Run the gates of a given circuit on a word whose letters are available. -/
theorem sub (w : W → W) (N : ℕ) (hw : ∀ x : W, x.length = n → (w x).length = N) (gs₀ : List G)
    {gs : List G} (h : ∀ j, Has n P gs fun x => (w x).getD j 0) :
    ∃ hs, Reach gs gs₀.length hs ∧ ∀ j, Has n P hs fun x => (ext gs₀ (w x)).getD j 0 := by
  induction gs₀ using List.reverseRecOn with
  | nil => exact ⟨gs, Reach.refl _ _, h⟩
  | append_singleton l g ih =>
    obtain ⟨hs, r, h1⟩ := ih
    obtain ⟨hs', r', h2⟩ := gate g.1 (h1 g.2.1) (h1 g.2.2)
    refine ⟨hs', by simpa using r.trans r', fun j => ?_⟩
    have e : ∀ x, ext (l ++ [g]) (w x) = ext l (w x) ++
        [g.1 ((ext l (w x)).getD g.2.1 0) ((ext l (w x)).getD g.2.2 0)] := fun x => ext_append _ _ _
    rcases lt_trichotomy j (N + l.length) with hj | hj | hj
    · refine ((h1 j).mono r').congr fun x hx _ => ?_
      rw [e, List.getD_append _ _ _ _ (by rw [ext_length, hw x hx]; exact hj)]
    · refine h2.congr fun x hx _ => ?_
      rw [e, List.getD_append_right _ _ _ _ (by rw [ext_length, hw x hx, hj]), ext_length, hw x hx,
        hj]
      simp
    · refine ((h1 j).mono r').congr fun x hx _ => ?_
      rw [List.getD_eq_default _ _ (by rw [ext_length, hw x hx]; omega),
        List.getD_eq_default _ _ (by rw [ext_length, hw x hx]; simp; omega)]

theorem stab (x : W) : stable474 x = x.filter (· ≠ 2) ++ List.replicate (x.count 2) 2 := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    by_cases h : a = 2
    · subst h
      simp [stable474, ih, List.replicate_succ']
    · simp [stable474, ih, h]

theorem stab_length (x : W) : (stable474 x).length = x.length := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    by_cases h : a = 2 <;> simp [stable474, ih, h]

theorem keep_count (x : W) : (x.filter (· ≠ 2)).length + x.count 2 = x.length := by
  rw [← stab_length x, stab]
  simp

/-- The complement of a symbol. -/
def co (a : Fin 3) : Fin 3 := if a = 2 then 0 else 2

theorem filter_co (x : W) : (x.map co).filter (· ≠ 2) = List.replicate (x.count 2) 0 := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    by_cases h : a = 2
    · subst h
      simpa [co, List.replicate_succ] using ih
    · simpa [co, h] using ih

theorem filter_map_keep {f : Fin 3 → Fin 3} (hf : ∀ a, f a = 2 ↔ a = 2) (x : W) :
    (x.map f).filter (· ≠ 2) = (x.filter (· ≠ 2)).map f := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    by_cases h : a = 2
    · have := (hf a).2 h
      simpa [h, this, (hf 2).2 rfl] using ih
    · have : f a ≠ 2 := fun e => h ((hf a).1 e)
      simpa [h, this] using ih

/-- The balanced word. -/
def wide (f : Fin 3 → Fin 3) (d : ℕ) (x : W) : W :=
  x.map f ++ (x.map co ++ (List.replicate d 0 ++ List.replicate d 2))

theorem wide_length (f : Fin 3 → Fin 3) (d : ℕ) (x : W) :
    (wide f d x).length = 2 * (x.length + d) := by
  simp [wide]
  omega

theorem wide_filter {f : Fin 3 → Fin 3} (hf : ∀ a, f a = 2 ↔ a = 2) (d : ℕ) (x : W) :
    (wide f d x).filter (· ≠ 2) =
      (x.filter (· ≠ 2)).map f ++ List.replicate (x.count 2 + d) 0 := by
  have h1 : (List.replicate d (0 : Fin 3)).filter (· ≠ 2) = List.replicate d 0 := by simp
  have h2 : (List.replicate d (2 : Fin 3)).filter (· ≠ 2) = [] := by simp
  rw [wide, List.filter_append, List.filter_append, List.filter_append, filter_map_keep hf,
    filter_co, h1, h2, List.append_nil, List.replicate_add]

theorem wide_count {f : Fin 3 → Fin 3} (hf : ∀ a, f a = 2 ↔ a = 2) (d : ℕ) (x : W) :
    (wide f d x).count 2 = x.length + d := by
  have h1 := keep_count (wide f d x)
  have h2 := keep_count x
  rw [wide_filter hf, wide_length, List.length_append, List.length_map, List.length_replicate] at h1
  omega

/-- The first letters of the sorted balanced word. -/
theorem wide_stable {f : Fin 3 → Fin 3} (hf : ∀ a, f a = 2 ↔ a = 2) (d : ℕ) (x : W) (i : ℕ)
    (hi : i < x.length) : (stable474 (wide f d x)).getD i 0 =
      if h : i < (x.filter (· ≠ 2)).length then f ((x.filter (· ≠ 2))[i]) else 0 := by
  have h2 := keep_count x
  rw [stab, wide_filter hf, List.append_assoc]
  split_ifs with h
  · rw [List.getD_append _ _ _ _ (by rwa [List.length_map]),
      List.getD_eq_getElem _ _ (by rwa [List.length_map]), List.getElem_map]
  · rw [List.getD_append_right _ _ _ _ (by rw [List.length_map]; omega), List.length_map,
      List.getD_append _ _ _ _ (by rw [List.length_replicate]; omega),
      List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]

/-- The letters of the balanced word need `2 * n + 2` gates. -/
theorem wide_reach (f : Fin 3 → Fin 3) (d : ℕ) (hn : 0 < n) {gs : List G}
    (h : ∀ i < n, Has n P gs fun x => x.getD i 0) :
    ∃ hs, Reach gs (2 * n + 2) hs ∧ ∀ j, Has n P hs fun x => (wide f d x).getD j 0 := by
  obtain ⟨g1, r1, h1⟩ := many (n := n) (P := P) (gs := gs) (fun i x => f (x.getD i 0)) 1 n
    fun K hs r i hi => gate (fun a _ => f a) ((h i hi).mono r) ((h i hi).mono r)
  obtain ⟨g2, r2, h2⟩ := many (n := n) (P := P) (gs := g1) (fun i x => co (x.getD i 0)) 1 n
    fun K hs r i hi => gate (fun a _ => co a) (((h i hi).mono r1).mono r) (((h i hi).mono r1).mono r)
  have h0 := ((h 0 hn).mono r1).mono r2
  obtain ⟨g3, r3, h3⟩ := gate (fun _ _ => 0) h0 h0
  obtain ⟨g4, r4, h4⟩ := gate (fun _ _ => 2) (h0.mono r3) (h0.mono r3)
  refine ⟨g4, (((r1.trans r2).trans r3).trans r4).le (by omega), fun j => ?_⟩
  by_cases c1 : j < n
  · refine ((((h1 j c1).mono r2).mono r3).mono r4).congr fun x hx _ => ?_
    rw [wide, List.getD_append _ _ _ _ (by rw [List.length_map]; omega),
      List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by rw [List.length_map]; omega),
      List.getElem_map]
  by_cases c2 : j < 2 * n
  · refine (((h2 (j - n) (by omega)).mono r3).mono r4).congr fun x hx _ => ?_
    rw [wide, List.getD_append_right _ _ _ _ (by rw [List.length_map]; omega), List.length_map, hx,
      List.getD_append _ _ _ _ (by rw [List.length_map]; omega),
      List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by rw [List.length_map]; omega),
      List.getElem_map]
  by_cases c3 : j < 2 * n + d
  · refine (h3.mono r4).congr fun x hx _ => ?_
    rw [wide, List.getD_append_right _ _ _ _ (by rw [List.length_map]; omega), List.length_map, hx,
      List.getD_append_right _ _ _ _ (by rw [List.length_map]; omega), List.length_map, hx,
      List.getD_append _ _ _ _ (by rw [List.length_replicate]; omega),
      List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
  by_cases c4 : j < 2 * n + 2 * d
  · refine h4.congr fun x hx _ => ?_
    rw [wide, List.getD_append_right _ _ _ _ (by rw [List.length_map]; omega), List.length_map, hx,
      List.getD_append_right _ _ _ _ (by rw [List.length_map]; omega), List.length_map, hx,
      List.getD_append_right _ _ _ _ (by rw [List.length_replicate]; omega), List.length_replicate,
      List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
  · refine (h3.mono r4).congr fun x hx _ => ?_
    rw [List.getD_eq_default _ _ (by rw [wide_length]; omega)]

theorem exists_power (n : ℕ) (hn : 0 < n) : ∃ k, n ≤ 2 ^ k ∧ 2 ^ k < 2 * n := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0, by simp, by simp⟩
  | succ n hn ih =>
    obtain ⟨k, h1, h2⟩ := ih
    by_cases h : n + 1 ≤ 2 ^ k
    · exact ⟨k, h, by omega⟩
    · exact ⟨k + 1, by rw [pow_succ]; omega, by rw [pow_succ]; omega⟩

theorem reduction (H : small474 nice474 stable474) : small474 (fun _ => True) stable474 := by
  obtain ⟨c, hc⟩ := H
  refine small_of_reach stab_length (8 * c + 9) fun n hn gs h => ?_
  obtain ⟨k, hk1, hk2⟩ := exists_power n hn
  obtain ⟨gs₀, out, hs, ho, hcor⟩ := hc (2 ^ (k + 1))
  have hN : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
  have key : ∀ f : Fin 3 → Fin 3, (∀ a, f a = 2 ↔ a = 2) → ∀ gs : List G,
      (∀ i < n, Has n (fun _ => True) gs fun x => x.getD i 0) →
      ∃ hs, Reach gs (2 * n + 2 + gs₀.length) hs ∧ ∀ i < n, Has n (fun _ => True) hs fun x =>
        (stable474 (wide f (2 ^ k - n) x)).getD i 0 := by
    intro f hf gs h
    obtain ⟨g1, r1, h1⟩ := wide_reach f (2 ^ k - n) hn h
    obtain ⟨g2, r2, h2⟩ := sub (wide f (2 ^ k - n)) (2 ^ (k + 1))
      (fun x hx => by rw [wide_length, hx]; omega) gs₀ h1
    refine ⟨g2, r1.trans r2, fun i hi => (h2 (out.getD i 0)).congr fun x hx _ => ?_⟩
    have hl : (wide f (2 ^ k - n) x).length = 2 ^ (k + 1) := by rw [wide_length, hx]; omega
    rw [← hcor _ hl ⟨⟨k + 1, hl⟩, by rw [wide_count hf, hl, hx]; omega⟩]
    change _ = (out.map fun j => (ext gs₀ (wide f (2 ^ k - n) x)).getD j 0).getD i 0
    rw [List.getD_eq_getElem _ _ (by omega : i < out.length),
      List.getD_eq_getElem (out.map _) _ (by rw [List.length_map]; omega), List.getElem_map]
  obtain ⟨g1, r1, h1⟩ := key id (by simp) gs h
  obtain ⟨g2, r2, h2⟩ := key (fun a => if a = 2 then 2 else 1) (by decide) g1
    fun i hi => (h i hi).mono r1
  obtain ⟨g3, r3, h3⟩ := many (n := n) (P := fun _ => True) (gs := g2)
    (fun i x => (stable474 x).getD i 0) 1 n fun K hs r i hi => by
      obtain ⟨g', r', h'⟩ := gate (fun a b => if b = 1 then a else 2)
        (((h1 i hi).mono r2).mono r) ((h2 i hi).mono r)
      refine ⟨g', r', h'.congr fun x hx _ => ?_⟩
      have hc := keep_count x
      rw [wide_stable (by simp) _ _ _ (by omega), wide_stable (by decide) _ _ _ (by omega), stab x]
      by_cases hr : i < (x.filter (· ≠ 2)).length
      · have hne : (x.filter (· ≠ 2))[i] ≠ 2 := by
          simpa using (List.mem_filter.1 (List.getElem_mem hr)).2
        rw [dite_eq_left hr, dite_eq_left hr, List.getD_append _ _ _ _ hr, List.getD_eq_getElem _ _ hr]
        exact (by decide : ∀ b : Fin 3, b ≠ 2 →
          (if (if b = 2 then (2 : Fin 3) else 1) = 1 then id b else 2) = b) _ hne
      · rw [dite_eq_right hr, dite_eq_right hr, List.getD_append_right _ _ _ _ (by omega),
          List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
        simp
  refine ⟨g3, ((r1.trans r2).trans r3).le ?_, h3⟩
  have : gs₀.length ≤ 4 * (c * n) := by
    calc gs₀.length ≤ c * 2 ^ (k + 1) := hs
      _ ≤ c * (4 * n) := Nat.mul_le_mul_left _ (by omega)
      _ = 4 * (c * n) := by ring
  have e : (8 * c + 9) * n = 8 * (c * n) + 9 * n := by ring
  rw [e]
  omega

theorem wishpool_solution : wishpool_target_prop := reduction
