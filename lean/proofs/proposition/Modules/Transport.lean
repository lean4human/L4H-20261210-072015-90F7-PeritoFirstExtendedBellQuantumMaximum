import Target

open scoped BigOperators Matrix Kronecker ComplexOrder MatrixOrder
open Matrix Finset

namespace PET

variable {a b c : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c]

noncomputable def relabel (e : a ≃ b) (M : Matrix a a ℂ) : Matrix b b ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ e M

lemma relabel_apply (e : a ≃ b) (M : Matrix a a ℂ) (i j : b) :
    relabel e M i j=M (e.symm i) (e.symm j) := rfl

lemma relabel_trace (e : a ≃ b) (M : Matrix a a ℂ) :
    trace (relabel e M)=trace M := by
  unfold trace
  exact Equiv.sum_comp e.symm (fun i => M i i)

lemma relabel_mul (e : a ≃ b) (M N : Matrix a a ℂ) :
    relabel e (M*N)=relabel e M*relabel e N := map_mul _ _ _

lemma relabel_star (e : a ≃ b) (M : Matrix a a ℂ) :
    relabel e (star M)=star (relabel e M) := by
  ext i j
  rfl

lemma relabel_one (e : a ≃ b) : relabel e (1 : Matrix a a ℂ)=1 := map_one _

lemma relabel_pow (e : a ≃ b) (M : Matrix a a ℂ) (d : ℕ) :
    relabel e (M^d)=(relabel e M)^d := map_pow _ _ _

lemma relabel_smul (e : a ≃ b) (M : Matrix a a ℂ) (z : ℂ) :
    relabel e (z • M)=z • relabel e M := by
  ext i j
  rfl

lemma relabel_add (e : a ≃ b) (M N : Matrix a a ℂ) :
    relabel e (M+N)=relabel e M+relabel e N := map_add _ _ _

lemma relabel_sum {ι : Type*} [Fintype ι] (e : a ≃ b) (M : ι → Matrix a a ℂ) :
    relabel e (∑ i,M i)=∑ i,relabel e (M i) := map_sum _ _ _

lemma relabel_unitary (e : a ≃ b) (M : Matrix a a ℂ) (h : M∈unitaryGroup a ℂ) :
    relabel e M∈unitaryGroup b ℂ := by
  apply mem_unitaryGroup_iff.mpr
  rw [←relabel_star,←relabel_mul,mem_unitaryGroup_iff.mp h,relabel_one]

lemma relabel_nonneg (e : a ≃ b) (M : Matrix a a ℂ) (h : M.PosSemidef) :
    (relabel e M).PosSemidef := h.submatrix e.symm

lemma relabel_tensor (e : a ≃ b) (M N : Matrix a a ℂ) :
    relabel (Equiv.prodCongr e e) (M ⊗ₖ N) = relabel e M ⊗ₖ relabel e N := by
  ext i j
  rfl

lemma trace_relabel_mul (e : a ≃ b) (M N : Matrix a a ℂ) :
    trace (relabel e M*relabel e N)=trace (M*N) := by
  rw [←relabel_mul,relabel_trace]

lemma transpose_star_cancel (M : Matrix a a ℂ) (h : M∈unitaryGroup a ℂ) :
    Mᵀ * star Mᵀ = 1 := by
  have hh := mem_unitaryGroup_iff'.mp h
  have ht := congrArg Matrix.transpose hh
  rw [transpose_mul,transpose_one] at ht
  have he : (star M)ᵀ = star Mᵀ := by ext i j; rfl
  rw [he] at ht
  exact ht

end PET
