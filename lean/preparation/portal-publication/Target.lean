import Mathlib

def wishpool_target_prop : Prop := (
∀ p : Nat, 1 ≤ p →
  ¬ ∃ vertex : Fin 7 → Fin (3 * p - 2),
    (∀ i j, vertex i = vertex j → i = j) ∧
      ∀ i j,
        let d := max (vertex i).val (vertex j).val - min (vertex i).val (vertex j).val
        (0 < d ∧ (d = 1 ∨ d + 1 = 3 * p - 2 ∨ d % 3 = 2)) ↔
          i.val + 1 = j.val ∨ j.val + 1 = i.val
)
