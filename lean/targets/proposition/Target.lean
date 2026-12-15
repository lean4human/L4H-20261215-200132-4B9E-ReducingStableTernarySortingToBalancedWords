import Mathlib.Data.List.Basic

def run474 (gs : List ((Fin 3 → Fin 3 → Fin 3) × ℕ × ℕ)) (out : List ℕ)
    (x : List (Fin 3)) : List (Fin 3) :=
  let v := gs.foldl (fun w g =>
    w ++ [g.1 (w.getD g.2.1 0) (w.getD g.2.2 0)]) x
  out.map (fun j => v.getD j 0)

def small474 (P : List (Fin 3) → Prop) (f : List (Fin 3) → List (Fin 3)) : Prop :=
  ∃ c : ℕ, ∀ n : ℕ, ∃ (gs : List ((Fin 3 → Fin 3 → Fin 3) × ℕ × ℕ)) (out : List ℕ),
    gs.length ≤ c * n ∧ out.length = n ∧
    ∀ x : List (Fin 3), x.length = n → P x → run474 gs out x = f x

def stable474 : List (Fin 3) → List (Fin 3)
  | [] => []
  | a :: x => if a = 2 then stable474 x ++ [2] else a :: stable474 x

def nice474 (x : List (Fin 3)) : Prop :=
  (∃ k : ℕ, x.length = 2 ^ k) ∧ 2 * x.count 2 = x.length

def wishpool_target_prop : Prop :=
  small474 nice474 stable474 → small474 (fun _ => True) stable474
