-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import Attainment

open PET

theorem wishpool_solution : wishpool_target_prop := by
  intro d hd
  refine ⟨attained d hd,?_⟩
  intro v hv
  obtain ⟨n,m,A,B,ρ,hA,hB,hval⟩ := hv
  rw [←hval]
  exact upper d hd A B ρ hA hB
