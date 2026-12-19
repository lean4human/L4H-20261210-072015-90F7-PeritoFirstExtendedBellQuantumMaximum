import Target
import Transport
import D5.S3.QuantumBounds.PeritoTsirelson

open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
open Matrix Finset
open D5.S3.Observer.WindowRegister
open D5.S3.QuantumBounds.PeritoTsirelson
open D5.S3.Quantum.Foundation.FiniteStateChannel

namespace PET

variable {n m : ℕ}

lemma extra_bound (ρ : PeritoExtendedTarget.DensityState n m)
    (U : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ)
    (hU : U∈unitaryGroup (Fin n × Fin m) ℂ) :
    (trace ((CStarMatrix.ofMatrix.symm ρ.1)*U)).re≤1 := by
  let R : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ := ρ.1
  have hR : R.PosSemidef := (map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm ρ.2.1).posSemidef
  have htr : trace R=1 := ρ.2.2
  have hQ : (star (1-U)*(1-U)).PosSemidef := by
    exact posSemidef_conjTranspose_mul_self _
  have he : star (1-U)*(1-U) = ((1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℂ)+1) - (U+star U) := by
    rw [star_sub,star_one,sub_mul,mul_sub,mul_sub,mem_unitaryGroup_iff'.mp hU]
    simp only [one_mul,mul_one]
    abel
  rw [he] at hQ
  have ht := RHLinalg.trace_mul_nonneg_of_posSemidef hR hQ
  have hc : trace (R*star U)=star (trace (R*U)) := by
    rw [←trace_conjTranspose,conjTranspose_mul,hR.isHermitian.eq,trace_mul_comm]
    rfl
  simp only [mul_sub,mul_add,mul_one,trace_sub,trace_add,htr,hc] at ht
  change 0≤((1+1:ℂ)-(trace (R*U)+star (trace (R*U)))).re at ht
  simp only [Complex.sub_re,Complex.add_re,Complex.star_def,Complex.conj_re,Complex.one_re] at ht
  norm_num at ht
  change (trace (R*U)).re≤1
  linarith

lemma extended_split (d : ℕ) (A : Fin 2→Matrix (Fin n) (Fin n) ℂ)
    (B : Fin (d+1)→Matrix (Fin m) (Fin m) ℂ)
    (ρ : PeritoExtendedTarget.DensityState n m) :
    PeritoExtendedTarget.bellValue d A B ρ =
      bellValue d A (B ∘ Fin.castSucc) ρ.1 +
        (trace ((CStarMatrix.ofMatrix.symm ρ.1)*(A 0 ⊗ₖ B (Fin.last d)))).re := by
  change (trace (CStarMatrix.ofMatrix.symm ρ.1 *
    (bellOperator d A (B ∘ Fin.castSucc) + A 0 ⊗ₖ B (Fin.last d)))).re = _
  rw [mul_add,trace_add,Complex.add_re]
  rfl

lemma upper (d : ℕ) (hd : 2≤d) (A : Fin 2→Matrix (Fin n) (Fin n) ℂ)
    (B : Fin (d+1)→Matrix (Fin m) (Fin m) ℂ)
    (ρ : PeritoExtendedTarget.DensityState n m)
    (hA : ∀ x,PeritoExtendedTarget.IsDObservable d (A x))
    (hB : ∀ y,PeritoExtendedTarget.IsDObservable d (B y)) :
    PeritoExtendedTarget.bellValue d A B ρ ≤ 2/Real.sin (Real.pi/(2*(d:ℝ)))+1 := by
  rw [extended_split]
  apply add_le_add
  · exact bell_value_le d hd A (B ∘ Fin.castSucc) ρ (fun x => (hA x).1) (fun y => (hB _).1)
  · exact extra_bound ρ _ (kronecker_mem_unitary (hA 0).1 (hB (Fin.last d)).1)

end PET
