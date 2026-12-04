module

public import PaperLib.Analysis.OperatorAlgebraClassification.CartanSubalgebra
public import PaperLib.Analysis.OperatorAlgebraClassification.StrongSolidity.SphereMultiplier


/-!
# Tensor Algebra $A \mathbin{\bar{\otimes}} R_B$ and Truncated Haagerup Kernel

This module proves the Ozawa–Popa weak compactness theorem (Ozawa–Popa 2010, Theorem 3.5) for
every injective von Neumann subalgebra $Q \le L(\mathbb{F}_2)$: for any finite subsets
$F_M \subset L(\mathbb{F}_2)$, $F_Q \subset \mathcal{U}(Q)$, and
$F_N \subset \mathcal{N}_{L(\mathbb{F}_2)}(Q)$, and any $\varepsilon > 0$, there exists a vector
$\eta \in \ell^2(\mathbb{F}_2 \times \mathbb{F}_2)$ satisfying:

1. $\langle \eta, (x \otimes 1)\eta \rangle \approx_\varepsilon \tau(x)$ for all $x \in F_M$;
2. $\|(q \otimes 1)\eta - (1 \otimes R_q)\eta\| < \varepsilon$ for all $q \in F_Q$;
3. $\|(u \otimes 1)\eta - (R_u \otimes u^* R_u)\eta\| < \varepsilon$ for all $u \in F_N$;
4. $\|(R_s \otimes 1)\eta\|^2 = \mathrm{Re}\langle \eta, (s s^* \otimes 1)\eta \rangle$
   for all $s \in L(\mathbb{F}_2)$.

The proof constructs the self-adjoint truncated Haagerup kernel $h_{r, N} \in L(\mathbb{F}_2)
\mathbin{\bar{\otimes}} R_Q$, bounds its trace pairings via `injective_haagTrunc_bilinear_bound`
and Kaplansky density, extracts $\eta = (h_{r, N})_+^{1/2} \Omega$ via `tracial_posPart_bound`,
and controls normalizer conjugation via `centralState_bilinear_tensor_bound` and
`tracial_powers_stormer`.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace ENNReal
open TauCeti

namespace VonNeumannAlgebra

open FreeTree

section TensorAlgebra

/-- Shorthand for the rank-2 free group $\mathbb{F}_2 = \mathrm{FreeGroup}\;\mathrm{Bool}$. -/
abbrev F2 : Type := FreeGroup Bool
/-- Shorthand for the Hilbert space $\ell^2(\mathbb{F}_2)$. -/
abbrev H2 : Type := lp (fun _ : F2 ↦ ℂ) 2
/-- Shorthand for the Hilbert space $\ell^2(\mathbb{F}_2 \times \mathbb{F}_2)$. -/
abbrev H2x2 : Type := lp (fun _ : F2 × F2 ↦ ℂ) 2

/-! ### Auxiliary Word-Length and Conditional-Expectation Identities -/

theorem wordLen_inv (g : F2) : wordLen g⁻¹ = wordLen g := by
  simp only [wordLen, FreeGroup.toWord_inv, FreeGroup.invRev_length]

private lemma subL2Proj_groupTomitaJ {G : Type*} [Group G]
    {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNM : N ≤ groupVonNeumannAlgebra G) (ξ : lp (fun _ : G ↦ ℂ) 2) :
    subL2Proj N (groupTomitaJ ξ) = groupTomitaJ (subL2Proj N ξ) := by
  have hmem1 : subL2Proj N (groupTomitaJ ξ) ∈ subL2 N :=
    Submodule.starProjection_apply_mem (subL2 N) _
  have hmem2 : groupTomitaJ (subL2Proj N ξ) ∈ subL2 N :=
    groupTomitaJ_mem_subL2 hNM (Submodule.starProjection_apply_mem (subL2 N) _)
  have hdiff_mem : subL2Proj N (groupTomitaJ ξ) - groupTomitaJ (subL2Proj N ξ) ∈ subL2 N :=
    (subL2 N).sub_mem hmem1 hmem2
  have horth : ∀ η ∈ subL2 N,
      ⟪η, subL2Proj N (groupTomitaJ ξ) - groupTomitaJ (subL2Proj N ξ)⟫_ℂ = 0 := by
    intro η hη
    have h1 : ⟪η, subL2Proj N (groupTomitaJ ξ)⟫_ℂ = ⟪η, groupTomitaJ ξ⟫_ℂ := by
      rw [subL2Proj_def, ← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr hη]
    have h2 : ⟪η, groupTomitaJ (subL2Proj N ξ)⟫_ℂ = ⟪η, groupTomitaJ ξ⟫_ℂ := by
      rw [inner_groupTomitaJ_right, subL2Proj_def, Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (groupTomitaJ_mem_subL2 hNM hη),
        ← inner_groupTomitaJ_right]
    rw [inner_sub_right, h1, h2, sub_self]
  have h0 := horth _ hdiff_mem
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- The trace-preserving conditional expectation $\mathbb{E}_N : L(G) \to N$ is star-preserving. -/
theorem groupCondExp_star {G : Type*} [Group G]
    {N : VonNeumannAlgebra (lp (fun _ : G ↦ ℂ) 2)}
    (hNM : N ≤ groupVonNeumannAlgebra G) (x : groupVonNeumannAlgebra G) :
    star (groupCondExp hNM x) = groupCondExp hNM (star x) := by
  apply Subtype.ext
  have hdiff : ((star (groupCondExp hNM x)).1 - (groupCondExp hNM (star x)).1)
      (groupDelta (1 : G)) = 0 := by
    rw [sub_apply, groupCondExp_apply_delta]
    change (star (groupCondExp hNM x).1) (groupDelta (1 : G)) -
      subL2Proj N ((star x.1) (groupDelta (1 : G))) = 0
    rw [← groupTomitaJ_apply_delta ⟨(groupCondExp hNM x).1, hNM (groupCondExp hNM x).2⟩,
      groupCondExp_apply_delta, ← groupTomitaJ_apply_delta x, subL2Proj_groupTomitaJ hNM,
      sub_self]
  exact sub_eq_zero.mp (eq_zero_of_apply_groupDelta_one'
    (hNM (sub_mem (star (groupCondExp hNM x)).2 (groupCondExp hNM (star x)).2)) hdiff)

/-! ### Tensor Algebra $A \mathbin{\bar{\otimes}} R_B$ and Tracial Vacuum State -/

/-- The vacuum vector $\Omega = \delta_1 \otimes \delta_1 \in \ell^2(\mathbb{F}_2 \times
\mathbb{F}_2)$. -/
noncomputable def tensorVac : H2x2 :=
  lpTensorVec (groupDelta (1 : F2)) (groupDelta (1 : F2))

theorem tensorVac_def : tensorVac = lpTensorVec (groupDelta (1 : F2)) (groupDelta (1 : F2)) := rfl

/-- Elementary tensor generators $\{a \otimes R_b : a \in A, b \in B\}$ on
$\ell^2(\mathbb{F}_2 \times \mathbb{F}_2)$. -/
def tensorGen (A B : VonNeumannAlgebra H2) (hBM : B ≤ groupVonNeumannAlgebra F2) :
    Set (H2x2 →L[ℂ] H2x2) :=
  {T | ∃ (a : A) (b : B),
    T = tensorLeftOp F2 a.1 * tensorRightOp F2 (rightMulOp ⟨b.1, hBM b.2⟩)}

theorem tensorGen_one (A B : VonNeumannAlgebra H2) (hBM : B ≤ groupVonNeumannAlgebra F2) :
    (1 : H2x2 →L[ℂ] H2x2) ∈ tensorGen A B hBM :=
  ⟨1, 1, by
    have h1 : (⟨(1 : B).1, hBM (1 : B).2⟩ : groupVonNeumannAlgebra F2) = 1 := rfl
    rw [h1, rightMulOp_one, tensorRightOp_one, mul_one]
    exact (tensorLeftOp_one F2).symm⟩

theorem tensorGen_mul {A B : VonNeumannAlgebra H2} {hBM : B ≤ groupVonNeumannAlgebra F2}
    {S T : H2x2 →L[ℂ] H2x2} (hS : S ∈ tensorGen A B hBM) (hT : T ∈ tensorGen A B hBM) :
    S * T ∈ tensorGen A B hBM := by
  rcases hS with ⟨a₁, b₁, rfl⟩
  rcases hT with ⟨a₂, b₂, rfl⟩
  refine ⟨a₁ * a₂, b₂ * b₁, ?_⟩
  have h1 : (tensorLeftOp F2 a₁.1 * tensorRightOp F2 (rightMulOp ⟨b₁.1, hBM b₁.2⟩)) *
      (tensorLeftOp F2 a₂.1 * tensorRightOp F2 (rightMulOp ⟨b₂.1, hBM b₂.2⟩)) =
      (tensorLeftOp F2 a₁.1 * tensorLeftOp F2 a₂.1) *
        (tensorRightOp F2 (rightMulOp ⟨b₁.1, hBM b₁.2⟩) *
          tensorRightOp F2 (rightMulOp ⟨b₂.1, hBM b₂.2⟩)) := by
    calc (tensorLeftOp F2 a₁.1 * tensorRightOp F2 (rightMulOp ⟨b₁.1, hBM b₁.2⟩)) *
          (tensorLeftOp F2 a₂.1 * tensorRightOp F2 (rightMulOp ⟨b₂.1, hBM b₂.2⟩))
        = tensorLeftOp F2 a₁.1 *
            (tensorRightOp F2 (rightMulOp ⟨b₁.1, hBM b₁.2⟩) * tensorLeftOp F2 a₂.1) *
            tensorRightOp F2 (rightMulOp ⟨b₂.1, hBM b₂.2⟩) := by
          simp only [mul_assoc]
      _ = tensorLeftOp F2 a₁.1 *
            (tensorLeftOp F2 a₂.1 * tensorRightOp F2 (rightMulOp ⟨b₁.1, hBM b₁.2⟩)) *
            tensorRightOp F2 (rightMulOp ⟨b₂.1, hBM b₂.2⟩) := by
          rw [tensorLeftOp_comm_tensorRightOp]
      _ = _ := by simp only [mul_assoc]
  rw [h1, ← tensorLeftOp_mul, ← tensorRightOp_mul, ← rightMulOp_mul]
  rfl

theorem tensorGen_star {A B : VonNeumannAlgebra H2} {hBM : B ≤ groupVonNeumannAlgebra F2}
    {S : H2x2 →L[ℂ] H2x2} (hS : S ∈ tensorGen A B hBM) :
    star S ∈ tensorGen A B hBM := by
  rcases hS with ⟨a, b, rfl⟩
  refine ⟨star a, star b, ?_⟩
  rw [star_mul, tensorLeftOp_star, tensorRightOp_star, rightMulOp_star,
    ← tensorLeftOp_comm_tensorRightOp]
  rfl

/-- Algebraic tensor `⋆`-subalgebra $\mathrm{span}\{a \otimes R_b : a \in A, b \in B\}$. -/
noncomputable def tensorStarSubalg (A B : VonNeumannAlgebra H2)
    (hBM : B ≤ groupVonNeumannAlgebra F2) :
    StarSubalgebra ℂ (H2x2 →L[ℂ] H2x2) :=
  let W := Submodule.span ℂ (tensorGen A B hBM)
  { carrier := (W : Set (H2x2 →L[ℂ] H2x2))
    one_mem' := Submodule.subset_span (tensorGen_one A B hBM)
    zero_mem' := W.zero_mem
    add_mem' := fun hx hy ↦ W.add_mem hx hy
    algebraMap_mem' := fun c ↦ by
      rw [Algebra.algebraMap_eq_smul_one]
      exact W.smul_mem c (Submodule.subset_span (tensorGen_one A B hBM))
    mul_mem' := fun {x y} hx hy ↦ by
      refine Submodule.span_induction (p := fun u _ ↦ u * y ∈ W) ?_ ?_ ?_ ?_ hx
      · intro u hu
        refine Submodule.span_induction (p := fun v _ ↦ u * v ∈ W) ?_ ?_ ?_ ?_ hy
        · intro v hv; exact Submodule.subset_span (tensorGen_mul hu hv)
        · rw [mul_zero]; exact W.zero_mem
        · intro v₁ v₂ _ _ hv₁ hv₂; rw [mul_add]; exact W.add_mem hv₁ hv₂
        · intro c v _ hv; rw [mul_smul_comm]; exact W.smul_mem c hv
      · rw [zero_mul]; exact W.zero_mem
      · intro u₁ u₂ _ _ hu₁ hu₂; rw [add_mul]; exact W.add_mem hu₁ hu₂
      · intro c u _ hu; rw [smul_mul_assoc]; exact W.smul_mem c hu
    star_mem' := fun {x} hx ↦ by
      refine Submodule.span_induction (p := fun u _ ↦ star u ∈ W) ?_ ?_ ?_ ?_ hx
      · intro u hu; exact Submodule.subset_span (tensorGen_star hu)
      · rw [star_zero]; exact W.zero_mem
      · intro u₁ u₂ _ _ hu₁ hu₂; rw [star_add]; exact W.add_mem hu₁ hu₂
      · intro c u _ hu; rw [star_smul]; exact W.smul_mem (star c) hu }

theorem mem_tensorStarSubalg_iff {A B : VonNeumannAlgebra H2}
    {hBM : B ≤ groupVonNeumannAlgebra F2} {T : H2x2 →L[ℂ] H2x2} :
    T ∈ tensorStarSubalg A B hBM ↔ T ∈ Submodule.span ℂ (tensorGen A B hBM) :=
  Iff.rfl

/-- The von Neumann tensor product $A \mathbin{\bar{\otimes}} R_B = \{a \otimes R_b\}''$. -/
noncomputable def tensorVNA (A B : VonNeumannAlgebra H2) (hBM : B ≤ groupVonNeumannAlgebra F2) :
    VonNeumannAlgebra H2x2 :=
  adjoin (tensorGen A B hBM)

theorem tensorVNA_def (A B : VonNeumannAlgebra H2) (hBM : B ≤ groupVonNeumannAlgebra F2) :
    tensorVNA A B hBM = adjoin (tensorGen A B hBM) := rfl

theorem tensorStarSubalg_le_tensorVNA (A B : VonNeumannAlgebra H2)
    (hBM : B ≤ groupVonNeumannAlgebra F2) :
    ∀ X ∈ tensorStarSubalg A B hBM, X ∈ tensorVNA A B hBM := by
  intro X hX
  refine Submodule.span_induction (p := fun u _ ↦ u ∈ tensorVNA A B hBM) ?_ ?_ ?_ ?_
    (mem_tensorStarSubalg_iff.mp hX)
  · intro u hu; exact subset_adjoin _ hu
  · exact zero_mem _
  · intro u v _ _ hu hv; exact add_mem hu hv
  · intro c u _ hu; exact SMulMemClass.smul_mem c hu

theorem tensorVNA_subset_bicommutant (A B : VonNeumannAlgebra H2)
    (hBM : B ≤ groupVonNeumannAlgebra F2) :
    (tensorVNA A B hBM : Set (H2x2 →L[ℂ] H2x2)) ⊆
      (tensorStarSubalg A B hBM : Set (H2x2 →L[ℂ] H2x2)).centralizer.centralizer := by
  let S := tensorStarSubalg A B hBM
  open scoped Pointwise in
  have hsub : tensorGen A B hBM ∪ star (tensorGen A B hBM) ⊆ (S : Set _) := by
    rintro T (hT | hT)
    · exact mem_tensorStarSubalg_iff.mpr (Submodule.subset_span hT)
    · rw [Set.mem_star] at hT
      have hmem : star T ∈ S := mem_tensorStarSubalg_iff.mpr (Submodule.subset_span hT)
      simpa using star_mem hmem
  have hcent : ∀ Y ∈ (S : Set _).centralizer, Y ∈ (tensorVNA A B hBM).commutant := by
    intro Y hY
    rw [tensorVNA, ← SetLike.mem_coe, coe_commutant_adjoin]
    intro X hX
    exact hY X (hsub hX)
  intro T hT Y hY
  exact (mem_commutant_iff.mp (hcent Y hY) T hT).symm

theorem tensorVNA_mono {A₁ A₂ B₁ B₂ : VonNeumannAlgebra H2}
    {hB₁ : B₁ ≤ groupVonNeumannAlgebra F2} {hB₂ : B₂ ≤ groupVonNeumannAlgebra F2}
    (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    tensorVNA A₁ B₁ hB₁ ≤ tensorVNA A₂ B₂ hB₂ := by
  rw [tensorVNA, adjoin_le_iff]
  rintro T ⟨a, b, rfl⟩
  exact subset_adjoin _ ⟨⟨a.1, hA a.2⟩, ⟨b.1, hB b.2⟩, rfl⟩

theorem exists_fin_sum_of_mem_tensorStarSubalg {A B : VonNeumannAlgebra H2}
    {hBM : B ≤ groupVonNeumannAlgebra F2} {Z : H2x2 →L[ℂ] H2x2}
    (hZ : Z ∈ tensorStarSubalg A B hBM) :
    ∃ (n : ℕ) (x : Fin n → A) (b : Fin n → B),
      Z = ∑ i : Fin n,
        tensorLeftOp F2 (x i).1 * tensorRightOp F2 (rightMulOp ⟨(b i).1, hBM (b i).2⟩) := by
  refine Submodule.span_induction
    (p := fun u _ ↦ ∃ (n : ℕ) (x : Fin n → A) (b : Fin n → B),
      u = ∑ i : Fin n,
        tensorLeftOp F2 (x i).1 * tensorRightOp F2 (rightMulOp ⟨(b i).1, hBM (b i).2⟩))
    ?_ ?_ ?_ ?_ (mem_tensorStarSubalg_iff.mp hZ)
  · rintro _ ⟨a, b, rfl⟩
    exact ⟨1, fun _ ↦ a, fun _ ↦ b, by simp⟩
  · exact ⟨0, Fin.elim0, Fin.elim0, by simp⟩
  · rintro u v _ _ ⟨n, x₁, b₁, rfl⟩ ⟨m, x₂, b₂, rfl⟩
    refine ⟨n + m, Fin.append x₁ x₂, Fin.append b₁ b₂, ?_⟩
    rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [Fin.append_left]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Fin.append_right]
  · rintro c u _ ⟨n, x, b, rfl⟩
    refine ⟨n, fun i ↦ c • x i, b, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change c • _ = tensorLeftOp F2 (c • (x i).1) * _
    rw [tensorLeftOp_smul, smul_mul_assoc]

/-- The vacuum vector state $\tau_2(X) = \langle \Omega, X \Omega \rangle$ on
$\mathcal{B}(\ell^2(\mathbb{F}_2 \times \mathbb{F}_2))$. -/
noncomputable def tensorTraceFun (X : H2x2 →L[ℂ] H2x2) : ℂ :=
  ⟪tensorVac, X tensorVac⟫_ℂ

theorem tensorTraceFun_def (X : H2x2 →L[ℂ] H2x2) :
    tensorTraceFun X = ⟪tensorVac, X tensorVac⟫_ℂ := rfl

@[simp]
theorem tensorTraceFun_one : tensorTraceFun 1 = 1 := by
  rw [tensorTraceFun, one_apply_eq_self, tensorVac, inner_lpTensorVec]
  have h1 : ⟪groupDelta (1 : F2), groupDelta (1 : F2)⟫_ℂ = 1 := by
    rw [inner_groupDelta_left, groupDelta_eq_single]; simp
  rw [h1, mul_one]

theorem tensorTraceFun_nonneg {X : H2x2 →L[ℂ] H2x2} (hX : 0 ≤ X) :
    0 ≤ tensorTraceFun X := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff] at hX
  have hsym : ⟪X tensorVac, tensorVac⟫_ℂ = ⟪tensorVac, X tensorVac⟫_ℂ :=
    hX.1 tensorVac tensorVac
  rw [tensorTraceFun, ← hsym]
  exact hX.2 tensorVac

private lemma tensorTraceFun_gen (a b : groupVonNeumannAlgebra F2) :
    tensorTraceFun (tensorLeftOp F2 a.1 * tensorRightOp F2 (rightMulOp b)) =
      groupTrace F2 a * groupTrace F2 b := by
  rw [tensorTraceFun, mul_apply_eq_comp, tensorVac, tensorRightOp_lpTensorVec,
    tensorLeftOp_lpTensorVec, inner_lpTensorVec, groupTrace_apply, groupTrace_apply]
  have hrb : rightMulOp b (groupDelta (1 : F2)) = b.1 (groupDelta (1 : F2)) := by
    have h := rightMulOp_apply_delta b (1 : groupVonNeumannAlgebra F2)
    simpa [one_mul] using h
  rw [hrb]

private lemma tensorTraceFun_tracial_starSubalg :
    ∀ X ∈ tensorStarSubalg (groupVonNeumannAlgebra F2) (groupVonNeumannAlgebra F2) le_rfl,
    ∀ Y ∈ tensorStarSubalg (groupVonNeumannAlgebra F2) (groupVonNeumannAlgebra F2) le_rfl,
      tensorTraceFun (X * Y) = tensorTraceFun (Y * X) := by
  intro X hX Y hY
  obtain ⟨n, x₁, b₁, rfl⟩ := exists_fin_sum_of_mem_tensorStarSubalg hX
  obtain ⟨m, x₂, b₂, rfl⟩ := exists_fin_sum_of_mem_tensorStarSubalg hY
  have hterm : ∀ (i : Fin n) (j : Fin m),
      tensorTraceFun
        ((tensorLeftOp F2 (x₁ i).1 * tensorRightOp F2 (rightMulOp (b₁ i))) *
          (tensorLeftOp F2 (x₂ j).1 * tensorRightOp F2 (rightMulOp (b₂ j)))) =
      tensorTraceFun
        ((tensorLeftOp F2 (x₂ j).1 * tensorRightOp F2 (rightMulOp (b₂ j))) *
          (tensorLeftOp F2 (x₁ i).1 * tensorRightOp F2 (rightMulOp (b₁ i)))) := by
    intro i j
    have hmul : ∀ (a₁ a₂ c₁ c₂ : groupVonNeumannAlgebra F2),
        (tensorLeftOp F2 a₁.1 * tensorRightOp F2 (rightMulOp c₁)) *
          (tensorLeftOp F2 a₂.1 * tensorRightOp F2 (rightMulOp c₂)) =
        tensorLeftOp F2 (a₁ * a₂).1 * tensorRightOp F2 (rightMulOp (c₂ * c₁)) :=
      fun a₁ a₂ c₁ c₂ ↦ by
      calc (tensorLeftOp F2 a₁.1 * tensorRightOp F2 (rightMulOp c₁)) *
            (tensorLeftOp F2 a₂.1 * tensorRightOp F2 (rightMulOp c₂))
          = tensorLeftOp F2 a₁.1 *
              (tensorRightOp F2 (rightMulOp c₁) * tensorLeftOp F2 a₂.1) *
              tensorRightOp F2 (rightMulOp c₂) := by simp only [mul_assoc]
        _ = tensorLeftOp F2 a₁.1 *
              (tensorLeftOp F2 a₂.1 * tensorRightOp F2 (rightMulOp c₁)) *
              tensorRightOp F2 (rightMulOp c₂) := by rw [tensorLeftOp_comm_tensorRightOp]
        _ = (tensorLeftOp F2 a₁.1 * tensorLeftOp F2 a₂.1) *
              (tensorRightOp F2 (rightMulOp c₁) * tensorRightOp F2 (rightMulOp c₂)) := by
            simp only [mul_assoc]
        _ = tensorLeftOp F2 (a₁ * a₂).1 * tensorRightOp F2 (rightMulOp (c₂ * c₁)) := by
            rw [← tensorLeftOp_mul, ← tensorRightOp_mul, ← rightMulOp_mul]; rfl
    rw [hmul, hmul, tensorTraceFun_gen, tensorTraceFun_gen,
      (isTracialState_groupTrace F2).map_mul_comm (x₁ i) (x₂ j),
      (isTracialState_groupTrace F2).map_mul_comm (b₂ j) (b₁ i)]
  have hLHS :
      tensorTraceFun
        ((∑ i : Fin n, tensorLeftOp F2 (x₁ i).1 * tensorRightOp F2 (rightMulOp (b₁ i))) *
          (∑ j : Fin m, tensorLeftOp F2 (x₂ j).1 * tensorRightOp F2 (rightMulOp (b₂ j)))) =
      ∑ i : Fin n, ∑ j : Fin m,
        tensorTraceFun
          ((tensorLeftOp F2 (x₁ i).1 * tensorRightOp F2 (rightMulOp (b₁ i))) *
            (tensorLeftOp F2 (x₂ j).1 * tensorRightOp F2 (rightMulOp (b₂ j)))) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    simp only [tensorTraceFun, sum_apply, inner_sum]
  have hRHS :
      tensorTraceFun
        ((∑ j : Fin m, tensorLeftOp F2 (x₂ j).1 * tensorRightOp F2 (rightMulOp (b₂ j))) *
          (∑ i : Fin n, tensorLeftOp F2 (x₁ i).1 * tensorRightOp F2 (rightMulOp (b₁ i)))) =
      ∑ j : Fin m, ∑ i : Fin n,
        tensorTraceFun
          ((tensorLeftOp F2 (x₂ j).1 * tensorRightOp F2 (rightMulOp (b₂ j))) *
            (tensorLeftOp F2 (x₁ i).1 * tensorRightOp F2 (rightMulOp (b₁ i)))) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    simp only [tensorTraceFun, sum_apply, inner_sum]
  rw [hLHS, hRHS, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ hterm i j

private lemma tensorTraceFun_tracial_left_approx
    {X Y : H2x2 →L[ℂ] H2x2}
    (hX : ∀ A ∈ tensorStarSubalg (groupVonNeumannAlgebra F2) (groupVonNeumannAlgebra F2) le_rfl,
      tensorTraceFun (X * A) = tensorTraceFun (A * X))
    (hY : Y ∈ tensorVNA (groupVonNeumannAlgebra F2) (groupVonNeumannAlgebra F2) le_rfl) :
    tensorTraceFun (X * Y) = tensorTraceFun (Y * X) := by
  let S := tensorStarSubalg (groupVonNeumannAlgebra F2) (groupVonNeumannAlgebra F2) le_rfl
  let r : ℝ := ‖Y‖ + 1
  have hr : 0 < r := by positivity
  let Y₀ : H2x2 →L[ℂ] H2x2 := ((r⁻¹ : ℝ) : ℂ) • Y
  have hY₀_mem : Y₀ ∈ (S : Set (H2x2 →L[ℂ] H2x2)).centralizer.centralizer :=
    tensorVNA_subset_bicommutant _ _ le_rfl (SMulMemClass.smul_mem _ hY)
  have hY₀_norm : ‖Y₀‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      inv_mul_le_iff₀ hr, mul_one]
    linarith
  have hY₀_eq : tensorTraceFun (X * Y₀) = tensorTraceFun (Y₀ * X) := by
    rw [← sub_eq_zero, ← norm_eq_zero]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    rw [zero_add]
    let M : ℝ := ‖X‖ + 1
    have hM : 0 < M := by positivity
    let δ : ℝ := ε / (2 * M)
    have hδ : 0 < δ := div_pos hε (by positivity)
    let vecs : Fin 2 → H2x2 := ![tensorVac, X tensorVac]
    obtain ⟨A, hAS, _, hA⟩ := kaplansky_sot_approx S hY₀_mem hY₀_norm vecs hδ
    have hA0 : ‖A tensorVac - Y₀ tensorVac‖ < δ := hA 0
    have hA1 : ‖A (X tensorVac) - Y₀ (X tensorVac)‖ < δ := hA 1
    have hΩ : ‖tensorVac‖ = 1 := by
      rw [tensorVac, norm_lpTensorVec]
      have h1 : ‖groupDelta (1 : F2)‖ = 1 := by
        rw [groupDelta_eq_single, lp.norm_single, norm_one]
        norm_num
      rw [h1, mul_one]
    have hsplit : tensorTraceFun (X * Y₀) - tensorTraceFun (Y₀ * X) =
        ⟪tensorVac, X (Y₀ tensorVac - A tensorVac)⟫_ℂ +
          ⟪tensorVac, A (X tensorVac) - Y₀ (X tensorVac)⟫_ℂ := by
      rw [map_sub, inner_sub_right, inner_sub_right]
      have hXA : tensorTraceFun (X * A) = tensorTraceFun (A * X) := hX A hAS
      simp only [tensorTraceFun, mul_apply_eq_comp] at hXA ⊢
      rw [hXA]; ring
    have h1 : ‖⟪tensorVac, X (Y₀ tensorVac - A tensorVac)⟫_ℂ‖ ≤ ‖X‖ * δ := by
      calc ‖⟪tensorVac, X (Y₀ tensorVac - A tensorVac)⟫_ℂ‖
          ≤ ‖tensorVac‖ * ‖X (Y₀ tensorVac - A tensorVac)‖ := norm_inner_le_norm _ _
        _ = ‖X (Y₀ tensorVac - A tensorVac)‖ := by rw [hΩ, one_mul]
        _ ≤ ‖X‖ * ‖Y₀ tensorVac - A tensorVac‖ := X.le_opNorm _
        _ = ‖X‖ * ‖A tensorVac - Y₀ tensorVac‖ := by rw [norm_sub_rev]
        _ ≤ ‖X‖ * δ := mul_le_mul_of_nonneg_left hA0.le (norm_nonneg X)
    have h2 : ‖⟪tensorVac, A (X tensorVac) - Y₀ (X tensorVac)⟫_ℂ‖ ≤ δ := by
      calc ‖⟪tensorVac, A (X tensorVac) - Y₀ (X tensorVac)⟫_ℂ‖
          ≤ ‖tensorVac‖ * ‖A (X tensorVac) - Y₀ (X tensorVac)‖ := norm_inner_le_norm _ _
        _ = ‖A (X tensorVac) - Y₀ (X tensorVac)‖ := by rw [hΩ, one_mul]
        _ ≤ δ := hA1.le
    have hMδ : M * δ = ε / 2 := by
      rw [show δ = ε / (2 * M) from rfl, mul_div_assoc', mul_comm 2 M,
        mul_div_mul_left _ _ hM.ne']
    rw [hsplit]
    calc ‖⟪tensorVac, X (Y₀ tensorVac - A tensorVac)⟫_ℂ +
            ⟪tensorVac, A (X tensorVac) - Y₀ (X tensorVac)⟫_ℂ‖
        ≤ ‖⟪tensorVac, X (Y₀ tensorVac - A tensorVac)⟫_ℂ‖ +
            ‖⟪tensorVac, A (X tensorVac) - Y₀ (X tensorVac)⟫_ℂ‖ := norm_add_le _ _
      _ ≤ ‖X‖ * δ + δ := add_le_add h1 h2
      _ = M * δ := by dsimp [M]; ring
      _ = ε / 2 := hMδ
      _ ≤ ε := by linarith
  have hY_eq : Y = ((r : ℝ) : ℂ) • Y₀ := by
    rw [show Y₀ = ((r⁻¹ : ℝ) : ℂ) • Y from rfl, smul_smul, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_smul]
  rw [hY_eq, mul_smul_comm, smul_mul_assoc]
  simp only [tensorTraceFun, smul_apply, inner_smul_right]
  rw [show ⟪tensorVac, (X * Y₀) tensorVac⟫_ℂ = tensorTraceFun (X * Y₀) from rfl, hY₀_eq]
  rfl

/-- The vacuum state $\tau_2$ is tracial on $L(\mathbb{F}_2) \mathbin{\bar{\otimes}}
R_{L(\mathbb{F}_2)}$. -/
theorem tensorTraceFun_tracial
    {X Y : H2x2 →L[ℂ] H2x2}
    (hX : X ∈ tensorVNA (groupVonNeumannAlgebra F2) (groupVonNeumannAlgebra F2) le_rfl)
    (hY : Y ∈ tensorVNA (groupVonNeumannAlgebra F2) (groupVonNeumannAlgebra F2) le_rfl) :
    tensorTraceFun (X * Y) = tensorTraceFun (Y * X) := by
  have hhalf : ∀ A ∈ tensorStarSubalg (groupVonNeumannAlgebra F2)
      (groupVonNeumannAlgebra F2) le_rfl,
      tensorTraceFun (Y * A) = tensorTraceFun (A * Y) := fun A hA ↦
    (tensorTraceFun_tracial_left_approx (fun B hB ↦ tensorTraceFun_tracial_starSubalg A hA B hB)
      hY).symm
  exact (tensorTraceFun_tracial_left_approx hhalf hX).symm

/-- The vacuum trace as a linear functional on any subalgebra $N \le L(\mathbb{F}_2)
\mathbin{\bar{\otimes}} R_{L(\mathbb{F}_2)}$. -/
noncomputable def tensorTrace (N : VonNeumannAlgebra H2x2) : N →ₗ[ℂ] ℂ where
  toFun X := tensorTraceFun X.1
  map_add' X Y := by
    change ⟪tensorVac, (X.1 + Y.1) tensorVac⟫_ℂ =
      ⟪tensorVac, X.1 tensorVac⟫_ℂ + ⟪tensorVac, Y.1 tensorVac⟫_ℂ
    rw [add_apply, inner_add_right]
  map_smul' c X := by
    simp only [tensorTraceFun, RingHom.id_apply, smul_eq_mul]
    change ⟪tensorVac, (c • X.1) tensorVac⟫_ℂ = c * ⟪tensorVac, X.1 tensorVac⟫_ℂ
    rw [smul_apply, inner_smul_right]

theorem tensorTrace_apply (N : VonNeumannAlgebra H2x2) (X : N) :
    tensorTrace N X = tensorTraceFun X.1 := rfl

/-! ### Commutant Identities on the Tensor Space -/

theorem rightMul_tensorLeft_mem_commutant (s : groupVonNeumannAlgebra F2) :
    tensorLeftOp F2 (rightMulOp s) ∈
      (tensorVNA (groupVonNeumannAlgebra F2) (groupVonNeumannAlgebra F2) le_rfl).commutant := by
  have hgen : ∀ (a b : groupVonNeumannAlgebra F2),
      (tensorLeftOp F2 a.1 * tensorRightOp F2 (rightMulOp b)) * tensorLeftOp F2 (rightMulOp s) =
      tensorLeftOp F2 (rightMulOp s) * (tensorLeftOp F2 a.1 * tensorRightOp F2 (rightMulOp b)) := by
    intro a b
    have hcomm_a : a.1 * rightMulOp s = rightMulOp s * a.1 :=
      mem_commutant_iff.mp (rightMulOp_mem_commutant s) a.1 a.2
    rw [mul_assoc, ← tensorLeftOp_comm_tensorRightOp, ← mul_assoc, ← tensorLeftOp_mul,
      hcomm_a, tensorLeftOp_mul, mul_assoc]
  rw [tensorVNA, ← SetLike.mem_coe, coe_commutant_adjoin]
  rintro T (⟨a, b, rfl⟩ | hT)
  · exact hgen a b
  · rw [Set.mem_star] at hT
    rcases tensorGen_star hT with ⟨a, b, hstar⟩
    have hTeq : T = tensorLeftOp F2 a.1 * tensorRightOp F2 (rightMulOp b) := by
      rw [← star_star T, hstar]
    rw [hTeq]
    exact hgen a b

theorem leftMul_tensorRight_mem_commutant (s : groupVonNeumannAlgebra F2) :
    tensorRightOp F2 s.1 ∈
      (tensorVNA (groupVonNeumannAlgebra F2) (groupVonNeumannAlgebra F2) le_rfl).commutant := by
  have hgen : ∀ (a b : groupVonNeumannAlgebra F2),
      (tensorLeftOp F2 a.1 * tensorRightOp F2 (rightMulOp b)) * tensorRightOp F2 s.1 =
      tensorRightOp F2 s.1 * (tensorLeftOp F2 a.1 * tensorRightOp F2 (rightMulOp b)) := by
    intro a b
    have hcomm_b : rightMulOp b * s.1 = s.1 * rightMulOp b :=
      (mem_commutant_iff.mp (rightMulOp_mem_commutant b) s.1 s.2).symm
    rw [mul_assoc, ← tensorRightOp_mul, hcomm_b, tensorRightOp_mul, ← mul_assoc,
      tensorLeftOp_comm_tensorRightOp, mul_assoc]
  rw [tensorVNA, ← SetLike.mem_coe, coe_commutant_adjoin]
  rintro T (⟨a, b, rfl⟩ | hT)
  · exact hgen a b
  · rw [Set.mem_star] at hT
    rcases tensorGen_star hT with ⟨a, b, hstar⟩
    have hTeq : T = tensorLeftOp F2 a.1 * tensorRightOp F2 (rightMulOp b) := by
      rw [← star_star T, hstar]
    rw [hTeq]
    exact hgen a b

theorem norm_sq_rightMul_tensorLeft_apply
    {d : H2x2 →L[ℂ] H2x2}
    (hd_mem : d ∈ tensorVNA (groupVonNeumannAlgebra F2) (groupVonNeumannAlgebra F2) le_rfl)
    (hd_sa : star d = d) (s : groupVonNeumannAlgebra F2) :
    ‖tensorLeftOp F2 (rightMulOp s) (d tensorVac)‖ ^ 2 =
      (⟪d tensorVac, tensorLeftOp F2 (s.1 * star s.1) (d tensorVac)⟫_ℂ).re := by
  have hcomm := DFunLike.congr_fun
    (mem_commutant_iff.mp (rightMul_tensorLeft_mem_commutant s) d hd_mem) tensorVac
  simp only [mul_apply_eq_comp] at hcomm
  have hvac : tensorLeftOp F2 (rightMulOp s) tensorVac = tensorLeftOp F2 s.1 tensorVac := by
    rw [tensorVac, tensorLeftOp_lpTensorVec, tensorLeftOp_lpTensorVec]
    have h1 := rightMulOp_apply_delta s (1 : groupVonNeumannAlgebra F2)
    simpa [one_mul] using congrArg (fun v ↦ lpTensorVec v (groupDelta (1 : F2))) h1
  have happly : tensorLeftOp F2 (rightMulOp s) (d tensorVac) =
      (d * tensorLeftOp F2 s.1) tensorVac := by
    rw [← hcomm, hvac, mul_apply_eq_comp]
  have hs_mem : tensorLeftOp F2 s.1 ∈
      tensorVNA (groupVonNeumannAlgebra F2) (groupVonNeumannAlgebra F2) le_rfl := by
    have h : tensorLeftOp F2 s.1 * tensorRightOp F2 (rightMulOp (1 : groupVonNeumannAlgebra F2)) ∈
        tensorVNA (groupVonNeumannAlgebra F2) (groupVonNeumannAlgebra F2) le_rfl :=
      subset_adjoin
        (tensorGen (groupVonNeumannAlgebra F2) (groupVonNeumannAlgebra F2) le_rfl)
        ⟨s, 1, rfl⟩
    rw [rightMulOp_one, tensorRightOp_one, mul_one] at h
    exact h
  have hs_star_mem : tensorLeftOp F2 (star s.1) ∈
      tensorVNA (groupVonNeumannAlgebra F2) (groupVonNeumannAlgebra F2) le_rfl := by
    rw [← tensorLeftOp_star]; exact star_mem hs_mem
  have hs_sq_mem : tensorLeftOp F2 (s.1 * star s.1) ∈
      tensorVNA (groupVonNeumannAlgebra F2) (groupVonNeumannAlgebra F2) le_rfl := by
    rw [tensorLeftOp_mul]; exact mul_mem hs_mem hs_star_mem
  have hinner_eq :
      ⟪tensorLeftOp F2 (rightMulOp s) (d tensorVac),
        tensorLeftOp F2 (rightMulOp s) (d tensorVac)⟫_ℂ =
      ⟪d tensorVac, tensorLeftOp F2 (s.1 * star s.1) (d tensorVac)⟫_ℂ := by
    rw [happly, ← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint,
      ← mul_apply_eq_comp, star_mul, hd_sa, tensorLeftOp_star]
    change tensorTraceFun (tensorLeftOp F2 (star s.1) * d * (d * tensorLeftOp F2 s.1)) = _
    rw [← mul_assoc (tensorLeftOp F2 (star s.1) * d) d (tensorLeftOp F2 s.1),
      tensorTraceFun_tracial (mul_mem (mul_mem hs_star_mem hd_mem) hd_mem) hs_mem,
      ← mul_assoc, ← mul_assoc, ← tensorLeftOp_mul,
      tensorTraceFun_tracial (mul_mem hs_sq_mem hd_mem) hd_mem]
    change ⟪tensorVac, (d * (tensorLeftOp F2 (s.1 * star s.1) * d)) tensorVac⟫_ℂ = _
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hd_sa]
  have hnorm_sq :
      (⟪tensorLeftOp F2 (rightMulOp s) (d tensorVac),
        tensorLeftOp F2 (rightMulOp s) (d tensorVac)⟫_ℂ).re =
      ‖tensorLeftOp F2 (rightMulOp s) (d tensorVac)‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖tensorLeftOp F2 (rightMulOp s) (d tensorVac)‖ : ℂ) ^ 2).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  rw [← hnorm_sq, hinner_eq]

/-! ### Truncated Haagerup Kernel and Exact Pairing Identity -/

/-- The finite-rank truncated Haagerup kernel
$h_{r, N} = \sum_{|g| \le N} r^{|g|} \lambda_{g^{-1}} \otimes R_{\mathbb{E}_Q(\lambda_g)} \in
L(\mathbb{F}_2) \mathbin{\bar{\otimes}} R_Q$. -/
noncomputable def haagKernel
    {Q : VonNeumannAlgebra H2} (hQM : Q ≤ groupVonNeumannAlgebra F2) (r : ℝ) (N : ℕ) :
    H2x2 →L[ℂ] H2x2 :=
  ∑ g ∈ (finite_wordLen_le N).toFinset,
    ((r ^ wordLen g : ℝ) : ℂ) •
      (tensorLeftOp F2 (leftRegularCLM F2 g⁻¹) *
        tensorRightOp F2
          (rightMulOp ⟨(groupCondExp hQM (leftRegularElem F2 g)).1,
            hQM (groupCondExp hQM (leftRegularElem F2 g)).2⟩))

theorem haagKernel_mem_starSubalg
    {Q : VonNeumannAlgebra H2} (hQM : Q ≤ groupVonNeumannAlgebra F2) (r : ℝ) (N : ℕ) :
    haagKernel hQM r N ∈ tensorStarSubalg (groupVonNeumannAlgebra F2) Q hQM := by
  refine sum_mem fun g _ ↦ SMulMemClass.smul_mem _ (mem_tensorStarSubalg_iff.mpr
    (Submodule.subset_span ?_))
  exact ⟨leftRegularElem F2 g⁻¹, groupCondExp hQM (leftRegularElem F2 g), rfl⟩

theorem haagKernel_isSelfAdjoint
    {Q : VonNeumannAlgebra H2} (hQM : Q ≤ groupVonNeumannAlgebra F2) (r : ℝ) (N : ℕ) :
    IsSelfAdjoint (haagKernel hQM r N) := by
  change star (haagKernel hQM r N) = haagKernel hQM r N
  dsimp [haagKernel]
  rw [star_sum]
  refine Finset.sum_equiv (Equiv.inv F2) ?_ ?_
  · intro g
    simp [Set.Finite.mem_toFinset]
  · intro g _
    rw [star_smul, star_trivial, star_mul, tensorLeftOp_star, tensorRightOp_star,
      rightMulOp_star, ← tensorLeftOp_comm_tensorRightOp, star_leftRegularCLM, inv_inv,
      show Equiv.inv F2 g = g⁻¹ from rfl, inv_inv, wordLen_inv]
    congr 2
    have hst : star (leftRegularElem F2 g) = leftRegularElem F2 g⁻¹ :=
      Subtype.ext (star_leftRegularCLM g)
    have hE : star (⟨(groupCondExp hQM (leftRegularElem F2 g)).1,
        hQM (groupCondExp hQM (leftRegularElem F2 g)).2⟩ : groupVonNeumannAlgebra F2) =
        ⟨(groupCondExp hQM (leftRegularElem F2 g⁻¹)).1,
          hQM (groupCondExp hQM (leftRegularElem F2 g⁻¹)).2⟩ := by
      apply Subtype.ext
      change (star (groupCondExp hQM (leftRegularElem F2 g))).1 = _
      rw [groupCondExp_star hQM, hst]
    rw [hE]

theorem tensorTraceFun_mul_haagKernel_gen
    {Q : VonNeumannAlgebra H2} (hQM : Q ≤ groupVonNeumannAlgebra F2) (r : ℝ) (N : ℕ)
    (a : groupVonNeumannAlgebra F2) (b : Q) :
    tensorTraceFun
        ((tensorLeftOp F2 a.1 * tensorRightOp F2 (rightMulOp ⟨b.1, hQM b.2⟩)) *
          haagKernel hQM r N) =
      groupTrace F2
        ⟨haagTrunc r N a.1 * b.1,
          mul_mem (haagTrunc_mem_groupVonNeumannAlgebra r N a.2) (hQM b.2)⟩ := by
  let B : Finset F2 := (finite_wordLen_le N).toFinset
  have hLHS :
      tensorTraceFun
        ((tensorLeftOp F2 a.1 * tensorRightOp F2 (rightMulOp ⟨b.1, hQM b.2⟩)) *
          haagKernel hQM r N) =
      ∑ g ∈ B, ⟪(star b.1 (groupDelta (1 : F2))) g,
          ((r ^ wordLen g : ℝ) : ℂ) * (a.1 (groupDelta (1 : F2))) g⟫_ℂ := by
    dsimp [haagKernel]
    rw [Finset.mul_sum]
    simp only [tensorTraceFun, sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← Complex.coe_smul, mul_smul_comm, smul_apply, inner_smul_right]
    let Eg : groupVonNeumannAlgebra F2 :=
      ⟨(groupCondExp hQM (leftRegularElem F2 g)).1,
        hQM (groupCondExp hQM (leftRegularElem F2 g)).2⟩
    have hprod :
        (tensorLeftOp F2 a.1 * tensorRightOp F2 (rightMulOp ⟨b.1, hQM b.2⟩)) *
          (tensorLeftOp F2 (leftRegularCLM F2 g⁻¹) * tensorRightOp F2 (rightMulOp Eg)) =
        tensorLeftOp F2 (a * leftRegularElem F2 g⁻¹).1 *
          tensorRightOp F2 (rightMulOp (Eg * ⟨b.1, hQM b.2⟩)) := by
      calc (tensorLeftOp F2 a.1 * tensorRightOp F2 (rightMulOp ⟨b.1, hQM b.2⟩)) *
            (tensorLeftOp F2 (leftRegularCLM F2 g⁻¹) * tensorRightOp F2 (rightMulOp Eg))
          = tensorLeftOp F2 a.1 *
              (tensorRightOp F2 (rightMulOp ⟨b.1, hQM b.2⟩) *
                tensorLeftOp F2 (leftRegularCLM F2 g⁻¹)) *
              tensorRightOp F2 (rightMulOp Eg) := by simp only [mul_assoc]
        _ = tensorLeftOp F2 a.1 *
              (tensorLeftOp F2 (leftRegularCLM F2 g⁻¹) *
                tensorRightOp F2 (rightMulOp ⟨b.1, hQM b.2⟩)) *
              tensorRightOp F2 (rightMulOp Eg) := by rw [tensorLeftOp_comm_tensorRightOp]
        _ = (tensorLeftOp F2 a.1 * tensorLeftOp F2 (leftRegularCLM F2 g⁻¹)) *
              (tensorRightOp F2 (rightMulOp ⟨b.1, hQM b.2⟩) *
                tensorRightOp F2 (rightMulOp Eg)) := by simp only [mul_assoc]
        _ = _ := by rw [← tensorLeftOp_mul, ← tensorRightOp_mul, ← rightMulOp_mul]; rfl
    change ((r ^ wordLen g : ℝ) : ℂ) * tensorTraceFun _ = _
    rw [hprod, tensorTraceFun_gen]
    have hf1 : groupTrace F2 (a * leftRegularElem F2 g⁻¹) =
        (a.1 (groupDelta (1 : F2))) g := by
      rw [(isTracialState_groupTrace F2).map_mul_comm, groupTrace_apply]
      change ⟪groupDelta (1 : F2),
        (leftRegularCLM F2 g⁻¹ * a.1) (groupDelta (1 : F2))⟫_ℂ = _
      rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, star_leftRegularCLM, inv_inv,
        leftRegularCLM_groupDelta, mul_one, inner_groupDelta_left]
    have hf2 : groupTrace F2 (Eg * ⟨b.1, hQM b.2⟩) =
        star ((star b.1 (groupDelta (1 : F2))) g) := by
      have hmulE : Eg * ⟨b.1, hQM b.2⟩ =
          ⟨(groupCondExp hQM (leftRegularElem F2 g * inclusion hQM b)).1,
            hQM (groupCondExp hQM (leftRegularElem F2 g * inclusion hQM b)).2⟩ := by
        apply Subtype.ext
        change (groupCondExp hQM (leftRegularElem F2 g) * b).1 = _
        rw [groupCondExp_mul_right hQM]
      rw [hmulE, groupTrace_groupCondExp, (isTracialState_groupTrace F2).map_mul_comm,
        groupTrace_apply]
      change ⟪groupDelta (1 : F2), (b.1 * leftRegularCLM F2 g) (groupDelta (1 : F2))⟫_ℂ = _
      rw [mul_apply_eq_comp, leftRegularCLM_groupDelta, mul_one,
        ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
        ← inner_conj_symm, inner_groupDelta_left, RCLike.star_def]
    rw [hf1, hf2, RCLike.star_def]
    ring
  have hRHS :
      groupTrace F2
        ⟨haagTrunc r N a.1 * b.1,
          mul_mem (haagTrunc_mem_groupVonNeumannAlgebra r N a.2) (hQM b.2)⟩ =
      ∑ g ∈ B, ⟪(star b.1 (groupDelta (1 : F2))) g,
          ((r ^ wordLen g : ℝ) : ℂ) * (a.1 (groupDelta (1 : F2))) g⟫_ℂ := by
    have htr := (isTracialState_groupTrace F2).map_mul_comm
      ⟨haagTrunc r N a.1, haagTrunc_mem_groupVonNeumannAlgebra r N a.2⟩
      ⟨b.1, hQM b.2⟩
    change groupTrace F2
      (⟨haagTrunc r N a.1, haagTrunc_mem_groupVonNeumannAlgebra r N a.2⟩ *
        ⟨b.1, hQM b.2⟩) = _
    rw [htr, groupTrace_apply]
    change ⟪groupDelta (1 : F2), (b.1 * haagTrunc r N a.1) (groupDelta (1 : F2))⟫_ℂ = _
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, lp.inner_eq_tsum, tsum_eq_sum (s := B)]
    · refine Finset.sum_congr rfl fun g hg ↦ ?_
      have hle : wordLen g ≤ N := (Set.Finite.mem_toFinset _).mp hg
      rw [haagTrunc_apply_delta_coeff r N a.1 g]
      simp [hle]
    · intro g hg
      have hnot : ¬ wordLen g ≤ N := fun h ↦ hg ((Set.Finite.mem_toFinset _).mpr h)
      rw [haagTrunc_apply_delta_coeff r N a.1 g]
      simp [hnot]
  rw [hLHS, hRHS]

theorem tensorTraceFun_mul_haagKernel_left
    {Q : VonNeumannAlgebra H2} (hQM : Q ≤ groupVonNeumannAlgebra F2) (r : ℝ) (N : ℕ)
    (a : groupVonNeumannAlgebra F2) :
    tensorTraceFun (tensorLeftOp F2 a.1 * haagKernel hQM r N) = groupTrace F2 a := by
  have h := tensorTraceFun_mul_haagKernel_gen hQM r N a 1
  have h1 : (⟨(1 : Q).1, hQM (1 : Q).2⟩ : groupVonNeumannAlgebra F2) = 1 := rfl
  rw [h1, rightMulOp_one, tensorRightOp_one, mul_one] at h
  rw [h, groupTrace_apply, groupTrace_apply]
  change ⟪groupDelta (1 : F2), (haagTrunc r N a.1 * 1) (groupDelta (1 : F2))⟫_ℂ =
    ⟪groupDelta (1 : F2), a.1 (groupDelta (1 : F2))⟫_ℂ
  rw [mul_one, inner_groupDelta_left, inner_groupDelta_left, haagTrunc_apply_delta_coeff r N a.1 1]
  have h0 : wordLen (1 : F2) = 0 := wordLen_eq_zero_iff.mpr rfl
  simp [h0]

theorem tensorTraceFun_haagKernel_unitBall_bound
    {Q : VonNeumannAlgebra H2} (hQM : Q ≤ groupVonNeumannAlgebra F2) (hQinj : Q.IsInjective)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ)
    {Z : H2x2 →L[ℂ] H2x2} (hZ : Z ∈ tensorVNA (groupVonNeumannAlgebra F2) Q hQM)
    (hZ_norm : ‖Z‖ ≤ 1) :
    ‖tensorTraceFun (Z * haagKernel hQM r N)‖ ≤ 1 + haagTruncTail r N := by
  let S := tensorStarSubalg (groupVonNeumannAlgebra F2) Q hQM
  have hbound := kaplansky_unitBall_bound S tensorVac (haagKernel hQM r N tensorVac)
    (1 + haagTruncTail r N) (fun A hAS hAnorm ↦ ?_) Z
    (tensorVNA_subset_bicommutant _ _ hQM hZ) hZ_norm
  · simpa [tensorTraceFun, mul_apply_eq_comp] using hbound
  · obtain ⟨n, x, b, rfl⟩ := exists_fin_sum_of_mem_tensorStarSubalg hAS
    have hval :
        ⟪tensorVac, (∑ i : Fin n, tensorLeftOp F2 (x i).1 *
            tensorRightOp F2 (rightMulOp ⟨(b i).1, hQM (b i).2⟩))
          (haagKernel hQM r N tensorVac)⟫_ℂ =
        ∑ i : Fin n, groupTrace F2
          ⟨haagTrunc r N (x i).1 * (b i).1,
            mul_mem (haagTrunc_mem_groupVonNeumannAlgebra r N (x i).2) (hQM (b i).2)⟩ := by
      rw [sum_apply, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact tensorTraceFun_mul_haagKernel_gen hQM r N (x i) (b i)
    rw [hval]
    have h1 := injective_haagTrunc_bilinear_bound hQM hQinj hr0 hr1 N Finset.univ x b
    have hnonneg : 0 ≤ 1 + haagTruncTail r N := by
      linarith [haagTruncTail_nonneg hr0 hr1 N]
    exact h1.trans (by nlinarith)


end TensorAlgebra

end VonNeumannAlgebra
