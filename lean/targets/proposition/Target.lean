import Mathlib

def wishpool_target_prop : Prop :=
  let admissible : AddMonoidAlgebra ℕ ℝ × ℕ → Prop := fun a =>
    a.1 ≠ 0 ∧
    (∀ r : ℝ, a.1.coeff r = a.1.coeff (-r)) ∧
    a.2 ≤ a.1.coeff 0 ∧
    a.2 % 2 = a.1.coeff 0 % 2
  let atom : AddMonoidAlgebra ℕ ℝ × ℕ → Prop := fun a =>
    admissible a ∧ a ≠ 1 ∧
    (∀ b c : AddMonoidAlgebra ℕ ℝ × ℕ,
      admissible b → admissible c → b * c = a → b = 1 ∨ c = 1)
  ∀ (t : ℝ), 0 < t →
    ∀ (j : ℕ), 1 ≤ j →
      let half := t / 2
      let orbit : AddMonoidAlgebra ℕ ℝ × ℕ :=
        (AddMonoidAlgebra.single half 1 + AddMonoidAlgebra.single (-half) 1, 0)
      ∀ length : ℕ,
        (∃ factors : List (AddMonoidAlgebra ℕ ℝ × ℕ),
          (∀ a ∈ factors, atom a) ∧
          factors.prod = orbit ^ (2 * j + 1) ∧ factors.length = length) ↔
        2 ≤ length ∧ length ≤ 2 * j + 1
