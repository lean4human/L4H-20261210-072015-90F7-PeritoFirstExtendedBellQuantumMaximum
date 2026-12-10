import Mathlib

open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder

noncomputable def PeritoExtendedTarget.root (d : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / d)

def PeritoExtendedTarget.IsDObservable (d : ℕ) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  A ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ A ^ d = 1

def PeritoExtendedTarget.DensityState (n m : ℕ) :=
  {ρ : CStarMatrix (Fin n × Fin m) (Fin n × Fin m) ℂ //
    0 ≤ ρ ∧ Matrix.trace ρ = 1}

/-- The operator before adding its adjoint and dividing by two in Eq. (10). -/
noncomputable def PeritoExtendedTarget.bellSum (d : ℕ) {n m : ℕ}
    (A : Fin 2 → Matrix (Fin n) (Fin n) ℂ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ :=
  (∑ x : Fin 2, ∑ y : Fin d,
    PeritoExtendedTarget.root d ^ (x.val * y.val) • (A x ⊗ₖ B y.castSucc)) +
    (A 0 ⊗ₖ B (Fin.last d))

noncomputable def PeritoExtendedTarget.bellValue (d : ℕ) {n m : ℕ}
    (A : Fin 2 → Matrix (Fin n) (Fin n) ℂ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ)
    (ρ : PeritoExtendedTarget.DensityState n m) : ℝ :=
  let densityMatrix : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ := ρ.1
  (Matrix.trace (densityMatrix * PeritoExtendedTarget.bellSum d A B)).re

def PeritoExtendedTarget.quantumValues (d : ℕ) : Set ℝ :=
  {v | ∃ (n m : ℕ) (A : Fin 2 → Matrix (Fin n) (Fin n) ℂ)
      (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ)
      (ρ : PeritoExtendedTarget.DensityState n m),
    (∀ x, PeritoExtendedTarget.IsDObservable d (A x)) ∧
    (∀ y, PeritoExtendedTarget.IsDObservable d (B y)) ∧
    PeritoExtendedTarget.bellValue d A B ρ = v}

/-- The exact, attained quantum maximum of the first extended functional. -/
def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    IsGreatest (PeritoExtendedTarget.quantumValues d)
      (2 / Real.sin (Real.pi / (2 * (d : ℝ))) + 1)
