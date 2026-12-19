import Extended

open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
open Matrix Finset
open D5.S3.Observer.WindowRegister
open D5.S3.QuantumBounds.PeritoTsirelson

namespace PET

lemma transposed_inverse_observable {a : Type*} [Fintype a] [DecidableEq a]
    (d : ℕ) (M : Matrix a a ℂ) (hM : IsDObservable d M) :
    IsDObservable d (star Mᵀ) := by
  refine ⟨?_,?_⟩
  · exact mem_unitaryGroup_iff'.mpr (by simpa using transpose_star_cancel M hM.1)
  · rw [←star_pow]
    have ht : Mᵀ ^ d=1 := by
      rw [←transpose_pow,hM.2,transpose_one]
    simp [ht]

lemma attained (d : ℕ) (hd : 2≤d) :
    (2/Real.sin (Real.pi/(2*(d:ℝ)))+1) ∈ PeritoExtendedTarget.quantumValues d := by
  let : NeZero d := ⟨by omega⟩
  let e : ZMod d ≃ Fin d := (Fintype.equivFin (ZMod d)).trans (finCongr (ZMod.card d))
  let A₀ : Fin 2 → Matrix (ZMod d) (ZMod d) ℂ := ![clockMatrix d,shiftMatrix d]
  let B₀ := peritoB d
  let B₁ : Fin (d+1) → Matrix (ZMod d) (ZMod d) ℂ :=
    Fin.lastCases (star (A₀ 0)ᵀ) B₀
  let R := maxEntangled (ZMod d)
  let A : Fin 2 → Matrix (Fin d) (Fin d) ℂ := fun i => relabel e (A₀ i)
  let B : Fin (d+1) → Matrix (Fin d) (Fin d) ℂ := fun i => relabel e (B₁ i)
  let S := relabel (Equiv.prodCongr e e) R
  have hR := max_entangled_density (ZMod d)
  have hS : 0≤CStarMatrix.ofMatrix S := by
    apply map_nonneg CStarMatrix.ofMatrixStarAlgEquiv
    exact (relabel_nonneg _ _ ((map_nonneg CStarMatrix.ofMatrixStarAlgEquiv.symm hR.1).posSemidef)).nonneg
  have htr : trace S=1 := (relabel_trace _ _).trans hR.2
  let ρ : PeritoExtendedTarget.DensityState d d := ⟨CStarMatrix.ofMatrix S,hS,htr⟩
  have hA₀ := clock_shift_observables d
  have hB₀ := (peritoB_spec d hd).1
  have hB₁ : ∀ y, IsDObservable d (B₁ y) := by
    intro y
    refine Fin.lastCases ?_ (fun j => ?_) y
    · simpa [B₁] using transposed_inverse_observable d (A₀ 0) (hA₀ 0)
    · simpa only [B₁,Fin.lastCases_castSucc,B₀,IsDObservable] using hB₀ j
  have hA : ∀ x, PeritoExtendedTarget.IsDObservable d (A x) := by
    intro x
    exact ⟨relabel_unitary _ _ (hA₀ x).1,
      by rw [←relabel_pow,(hA₀ x).2,relabel_one]⟩
  have hB : ∀ y, PeritoExtendedTarget.IsDObservable d (B y) := by
    intro y
    exact ⟨relabel_unitary _ _ (hB₁ y).1,
      by rw [←relabel_pow,(hB₁ y).2,relabel_one]⟩
  have hmain : bellOperator d A (B ∘ Fin.castSucc) =
      relabel (Equiv.prodCongr e e) (bellOperator d A₀ B₀) := by
    unfold bellOperator
    simp only [relabel_sum,relabel_smul,relabel_tensor,A,B,Function.comp_apply,B₁,Fin.lastCases_castSucc]
  have hval : bellValue d A (B ∘ Fin.castSucc) ρ.1 =
      bellValue d A₀ B₀ R := by
    unfold bellValue
    rw [hmain]
    change (trace (S*relabel (Equiv.prodCongr e e) (bellOperator d A₀ B₀))).re=_
    rw [trace_relabel_mul]
  have hlast : (trace (S*(A 0 ⊗ₖ B (Fin.last d)))).re=1 := by
    have he : A 0 ⊗ₖ B (Fin.last d)=
        relabel (Equiv.prodCongr e e) (A₀ 0 ⊗ₖ star (A₀ 0)ᵀ) := by
      simp [relabel_tensor,A,B,B₁]
    rw [he,trace_relabel_mul,max_entangled_trace,transpose_star_cancel _ (hA₀ 0).1,
      trace_one,ZMod.card]
    have hdC : (d:ℂ)≠0 := by exact_mod_cast (NeZero.ne d)
    simp [hdC]
  refine ⟨d,d,A,B,ρ,hA,hB,?_⟩
  rw [extended_split,hval]
  have h := result d hd
  have hh : bellValue d A₀ B₀ R = 2/Real.sin (Real.pi/(2*(d:ℝ))) := h.2.2.2.2
  rw [hh]
  rw [show CStarMatrix.ofMatrix.symm ρ.1 = S from rfl,hlast]

end PET
