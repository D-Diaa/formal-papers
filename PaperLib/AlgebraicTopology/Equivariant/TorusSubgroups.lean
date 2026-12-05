module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Connected Subgroups, Virtual Representations, Euler Classes, and Rank-1 Divisors of a Torus

Layer 3 equivariant infrastructure for a compact $r$-torus $\mathbb{T}^r = \mathrm{UnitAddTorus}
(\mathrm{Fin}\, r) = (\mathbb{R} / \mathbb{Z})^r$: characters and connected closed subgroups via
rational character subspaces, codimension and cotoral inclusions, rational dot-product duality,
complex virtual representations and fixed-point dimension functions, Euler-class multiplicative
sets $\mathcal{E}_H$ with infinite-field subspace avoidance, and rank-$1$ cyclic subgroups together
with Greenlees's divisor-effectiveness correspondence.

## Main declarations

- `AlgebraicTopology.torusCharHom`, `AlgebraicTopology.torusCharKer`,
  `AlgebraicTopology.saturatedCharLattice`, `AlgebraicTopology.dualTorusSubgroup`,
  `AlgebraicTopology.dualTorusSubgroup_le_iff`, `AlgebraicTopology.dualTorusSubgroup_injective`:
  characters, saturated character lattices, and order-reversing duality with connected closed
  subgroups of $\mathbb{T}^r$.
- `AlgebraicTopology.torusCodim`, `AlgebraicTopology.torusDim`, `AlgebraicTopology.IsCotoralOne`,
  `AlgebraicTopology.exists_cotoralOne_between_of_lt`, `AlgebraicTopology.torusDualSubspace`,
  `AlgebraicTopology.torusDualSubspaceEquiv`, `AlgebraicTopology.torusCodim_torusDualSubspace`:
  codimension, dimension, cotoral steps, and involutive dot-product duality.
- `AlgebraicTopology.TorusVirtualRep`, `AlgebraicTopology.TorusVirtualRep.IsActual`,
  `AlgebraicTopology.TorusVirtualRep.posPart`, `AlgebraicTopology.TorusVirtualRep.negPart`,
  `AlgebraicTopology.TorusVirtualRep.HasNoTrivialSummand`,
  `AlgebraicTopology.TorusVirtualRep.complexFixedDim`,
  `AlgebraicTopology.TorusVirtualRep.realFixedDim`,
  `AlgebraicTopology.TorusVirtualRep.complexFixedDimSubgroup`,
  `AlgebraicTopology.TorusVirtualRep.realFixedDimSubgroup`,
  `AlgebraicTopology.TorusVirtualRep.IsEffectiveDim`,
  `AlgebraicTopology.TorusVirtualRep.IsEffectiveSubgroupDim`:
  complex virtual representations and connected/subgroup fixed-point dimension functions.
- `AlgebraicTopology.charEulerClass`, `AlgebraicTopology.exists_mem_notMem_biUnion_submodule`,
  `AlgebraicTopology.eulerSubmonoid`, `AlgebraicTopology.zero_notMem_eulerSubmonoid`,
  `AlgebraicTopology.charEulerClass_mem_eulerSubmonoid_iff`,
  `AlgebraicTopology.jointCharSubspace`,
  `AlgebraicTopology.prod_charEulerClass_mem_eulerSubmonoid_iff`:
  character Euler classes, multiplicative sets $\mathcal{E}_H$, infinite-field subspace avoidance,
  and joint kernel support criteria.
- `AlgebraicTopology.cyclicSubgroup`, `AlgebraicTopology.cyclicSubgroup_le_iff`,
  `AlgebraicTopology.cyclicSubgroup_injective`, `AlgebraicTopology.rankOneTorusCyclicSubgroup`,
  `AlgebraicTopology.rankOneFixedDim`, `AlgebraicTopology.rankOnePrincipalDivisor`,
  `AlgebraicTopology.rankOneDivisor`, `AlgebraicTopology.rankOneDivisor_apply`,
  `AlgebraicTopology.rankOneDivisor_effective_iff`:
  finite cyclic subgroups of $\mathbb{T}^1$ and the rank-$1$ divisor-effectiveness correspondence.
-/

@[expose] public section

noncomputable section

namespace AlgebraicTopology

/-! ### 1. Characters, Connected Closed Subgroups, Codimension, Cotoral Inclusions, and Duality -/

section TorusCharacters

variable {r : ℕ}

/-- The additive character `g ↦ ∑ i, α i • g i` of the compact `r`-torus associated to an integer
weight vector `α : Fin r → ℤ`. -/
def torusCharHom (α : Fin r → ℤ) : UnitAddTorus (Fin r) →+ UnitAddCircle where
  toFun g := ∑ i, α i • g i
  map_zero' := by simp
  map_add' g h := by simp [smul_add, Finset.sum_add_distrib]

@[simp, grind =] theorem torusCharHom_apply (α : Fin r → ℤ) (g : UnitAddTorus (Fin r)) :
    torusCharHom α g = ∑ i, α i • g i := rfl

/-- Every torus character `torusCharHom α` is continuous. -/
theorem continuous_torusCharHom (α : Fin r → ℤ) : Continuous (torusCharHom α) := by
  change Continuous fun g : UnitAddTorus (Fin r) ↦ ∑ i, α i • g i
  fun_prop

/-- The kernel subgroup `ker (torusCharHom α)` of a torus character `α : Fin r → ℤ`. -/
def torusCharKer (α : Fin r → ℤ) : AddSubgroup (UnitAddTorus (Fin r)) :=
  (torusCharHom α).ker

theorem torusCharKer_def (α : Fin r → ℤ) : torusCharKer α = (torusCharHom α).ker := rfl

@[simp, grind =] theorem mem_torusCharKer_iff (α : Fin r → ℤ) (g : UnitAddTorus (Fin r)) :
    g ∈ torusCharKer α ↔ ∑ i, α i • g i = 0 := Iff.rfl

/-- The kernel of any torus character is closed in `UnitAddTorus (Fin r)`. -/
theorem isClosed_torusCharKer (α : Fin r → ℤ) :
    IsClosed (torusCharKer α : Set (UnitAddTorus (Fin r))) :=
  isClosed_singleton.preimage (continuous_torusCharHom α)

/-- The saturated lattice of integer weights `α : Fin r → ℤ` whose rational cast lies in a
`ℚ`-subspace `W ≤ (Fin r → ℚ)`. -/
def saturatedCharLattice (W : Submodule ℚ (Fin r → ℚ)) : AddSubgroup (Fin r → ℤ) where
  carrier := {α | (fun i ↦ (α i : ℚ)) ∈ W}
  zero_mem' := by
    have h : (fun i : Fin r ↦ (((0 : Fin r → ℤ) i : ℤ) : ℚ)) = 0 := by ext i; simp
    rw [Set.mem_ofPred_eq, h]; exact W.zero_mem
  add_mem' {α β} hα hβ := by
    have h : (fun i ↦ ((α + β) i : ℚ)) = (fun i ↦ (α i : ℚ)) + fun i ↦ (β i : ℚ) := by
      ext i; simp
    rw [Set.mem_ofPred_eq, h]; exact W.add_mem hα hβ
  neg_mem' {α} hα := by
    have h : (fun i ↦ ((-α) i : ℚ)) = -fun i ↦ (α i : ℚ) := by ext i; simp
    rw [Set.mem_ofPred_eq, h]; exact W.neg_mem hα

@[simp, grind =] theorem mem_saturatedCharLattice_iff (W : Submodule ℚ (Fin r → ℚ))
    (α : Fin r → ℤ) : α ∈ saturatedCharLattice W ↔ (fun i ↦ (α i : ℚ)) ∈ W := Iff.rfl

@[simp] theorem saturatedCharLattice_bot :
    saturatedCharLattice (⊥ : Submodule ℚ (Fin r → ℚ)) = ⊥ := by ext α; simp [funext_iff]

@[simp] theorem saturatedCharLattice_top :
    saturatedCharLattice (⊤ : Submodule ℚ (Fin r → ℚ)) = ⊤ := by ext α; simp

theorem saturatedCharLattice_mono : Monotone (saturatedCharLattice (r := r)) :=
  fun _ _ hW _ hα ↦ hW hα

/-- The connected closed subgroup of `UnitAddTorus (Fin r)` dual to a rational character subspace
`W : Submodule ℚ (Fin r → ℚ)`, defined as the joint kernel of all characters in
`saturatedCharLattice W`. -/
def dualTorusSubgroup (W : Submodule ℚ (Fin r → ℚ)) : AddSubgroup (UnitAddTorus (Fin r)) :=
  ⨅ α ∈ saturatedCharLattice W, torusCharKer α

theorem dualTorusSubgroup_def (W : Submodule ℚ (Fin r → ℚ)) :
    dualTorusSubgroup W = ⨅ α ∈ saturatedCharLattice W, torusCharKer α := rfl

@[simp, grind =] theorem mem_dualTorusSubgroup_iff (W : Submodule ℚ (Fin r → ℚ))
    (g : UnitAddTorus (Fin r)) :
    g ∈ dualTorusSubgroup W ↔ ∀ α : Fin r → ℤ, (fun i ↦ (α i : ℚ)) ∈ W → ∑ i, α i • g i = 0 := by
  simp [dualTorusSubgroup]

/-- Every dual torus subgroup `dualTorusSubgroup W` is closed in `UnitAddTorus (Fin r)`. -/
theorem isClosed_dualTorusSubgroup (W : Submodule ℚ (Fin r → ℚ)) :
    IsClosed (dualTorusSubgroup W : Set (UnitAddTorus (Fin r))) := by
  have hEq : (dualTorusSubgroup W : Set (UnitAddTorus (Fin r))) =
      ⋂ (α : Fin r → ℤ) (_ : α ∈ saturatedCharLattice W),
        (torusCharKer α : Set (UnitAddTorus (Fin r))) := by ext g; simp
  rw [hEq]
  exact isClosed_iInter fun α ↦ isClosed_iInter fun _ ↦ isClosed_torusCharKer α

@[simp] theorem dualTorusSubgroup_bot : dualTorusSubgroup (⊥ : Submodule ℚ (Fin r → ℚ)) = ⊤ := by
  ext g
  simp only [mem_dualTorusSubgroup_iff, Submodule.mem_bot, AddSubgroup.mem_top, iff_true]
  intro α hα
  have hα0 : α = 0 := funext fun i ↦ by simpa using congr_fun hα i
  simp [hα0]

@[simp] theorem dualTorusSubgroup_top : dualTorusSubgroup (⊤ : Submodule ℚ (Fin r → ℚ)) = ⊥ := by
  ext g
  simp only [mem_dualTorusSubgroup_iff, Submodule.mem_top, forall_true_left, AddSubgroup.mem_bot]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun hg ↦ by simp [hg]⟩
  classical simpa [Pi.single_apply] using h (Pi.single i (1 : ℤ))

/-- The map `W ↦ dualTorusSubgroup W` reverses inclusions of rational character subspaces. -/
theorem dualTorusSubgroup_antitone : Antitone (dualTorusSubgroup (r := r)) :=
  fun _ _ hW _ hg ↦ (mem_dualTorusSubgroup_iff _ _).mpr fun α hα ↦
    (mem_dualTorusSubgroup_iff _ _).mp hg α (hW hα)

private lemma exists_int_clear_den (v : Fin r → ℚ) :
    ∃ (D : ℕ) (α : Fin r → ℤ), D ≠ 0 ∧ (fun i ↦ (α i : ℚ)) = (D : ℚ) • v := by
  let D : ℕ := ∏ i : Fin r, (v i).den
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ (v i).den_nz
  refine ⟨D, fun i ↦ (v i).num * ((D / (v i).den : ℕ) : ℤ), hD, funext fun i ↦ ?_⟩
  have hdvd : (v i).den ∣ D := Finset.dvd_prod_of_mem (fun j ↦ (v j).den) (Finset.mem_univ i)
  have hden0 : ((v i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v i).den_nz
  have hmul : ((D / (v i).den : ℕ) : ℚ) * ((v i).den : ℚ) = (D : ℚ) := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  calc (((v i).num * ((D / (v i).den : ℕ) : ℤ) : ℤ) : ℚ)
      = ((v i).num : ℚ) * ((D / (v i).den : ℕ) : ℚ) := by push_cast; rfl
    _ = (((v i).num : ℚ) / ((v i).den : ℚ)) * (((v i).den : ℚ) * ((D / (v i).den : ℕ) : ℚ)) := by
        field_simp [hden0]
    _ = v i * (D : ℚ) := by rw [Rat.num_div_den, mul_comm ((v i).den : ℚ), hmul]
    _ = ((D : ℚ) • v) i := by simp [mul_comm]

private lemma linearMap_eval_int_cast (φ : (Fin r → ℚ) →ₗ[ℚ] ℚ) (β : Fin r → ℤ) :
    φ (fun i ↦ (β i : ℚ)) = ∑ i, (β i : ℚ) * φ (Pi.single i 1) := by
  classical
  have hdecomp : (fun i ↦ (β i : ℚ)) = ∑ i : Fin r, (β i : ℚ) • Pi.single i (1 : ℚ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hdecomp]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]

private lemma sum_zsmul_coe_rat (φ : (Fin r → ℚ) →ₗ[ℚ] ℚ) (β : Fin r → ℤ) :
    (∑ i, β i • ((φ (Pi.single i 1) : ℝ) : UnitAddCircle)) =
      ((φ (fun i ↦ (β i : ℚ)) : ℝ) : UnitAddCircle) := by
  have hsum : (∑ i, β i • ((φ (Pi.single i 1) : ℝ) : UnitAddCircle)) =
      ((∑ i, (β i : ℝ) * (φ (Pi.single i 1) : ℝ) : ℝ) : UnitAddCircle) := by
    change _ = (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))
      (∑ i, (β i : ℝ) * (φ (Pi.single i 1) : ℝ))
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change β i • ((φ (Pi.single i 1) : ℝ) : UnitAddCircle) = _
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul]; rfl
  rw [hsum, linearMap_eval_int_cast]; congr 1; push_cast; rfl

private lemma coe_half_ne_zero : (((1 / 2 : ℚ) : ℝ) : UnitAddCircle) ≠ 0 := by
  intro h
  rw [AddCircle.coe_eq_zero_iff] at h
  obtain ⟨n, hn⟩ := h
  rw [zsmul_eq_mul, mul_one] at hn
  have h2 : (2 : ℤ) * n = 1 := by
    have hr : ((2 * n : ℤ) : ℝ) = (1 : ℝ) := by push_cast at hn ⊢; linarith
    exact_mod_cast hr
  omega

/-- A dual torus subgroup `dualTorusSubgroup W` is contained in `torusCharKer α` if and only if
the rational cast of `α` lies in `W`. -/
theorem dualTorusSubgroup_le_torusCharKer_iff (W : Submodule ℚ (Fin r → ℚ)) (α : Fin r → ℤ) :
    dualTorusSubgroup W ≤ torusCharKer α ↔ (fun i ↦ (α i : ℚ)) ∈ W := by
  refine ⟨fun hle ↦ ?_, fun hα g hg ↦ (mem_dualTorusSubgroup_iff W g).mp hg α hα⟩
  by_contra hnot
  obtain ⟨f, hfα, hWf⟩ := Submodule.exists_le_ker_of_notMem hnot
  let φ : (Fin r → ℚ) →ₗ[ℚ] ℚ := ((2 * f (fun i ↦ (α i : ℚ)))⁻¹) • f
  have hWφ : W ≤ LinearMap.ker φ := fun w hw ↦ by simp [φ, LinearMap.mem_ker.mp (hWf hw)]
  have hφα : φ (fun i ↦ (α i : ℚ)) = 1 / 2 := by
    simp only [φ, LinearMap.smul_apply, smul_eq_mul]; field_simp [hfα]
  let g : UnitAddTorus (Fin r) := fun i ↦ ((φ (Pi.single i 1) : ℝ) : UnitAddCircle)
  have hgW : g ∈ dualTorusSubgroup W := (mem_dualTorusSubgroup_iff W g).mpr fun β hβ ↦ by
    rw [sum_zsmul_coe_rat, LinearMap.mem_ker.mp (hWφ hβ)]; simp
  have hgα : ∑ i, α i • g i = 0 := hle hgW
  rw [sum_zsmul_coe_rat, hφα] at hgα
  exact coe_half_ne_zero hgα

/-- Inclusion of dual torus subgroups is equivalent to reverse inclusion of rational character
subspaces. -/
theorem dualTorusSubgroup_le_iff (W₁ W₂ : Submodule ℚ (Fin r → ℚ)) :
    dualTorusSubgroup W₂ ≤ dualTorusSubgroup W₁ ↔ W₁ ≤ W₂ := by
  refine ⟨fun hle v hv₁ ↦ ?_, fun hle ↦ dualTorusSubgroup_antitone hle⟩
  obtain ⟨D, α, hD, hα⟩ := exists_int_clear_den v
  have hα₁ : (fun i ↦ (α i : ℚ)) ∈ W₁ := hα ▸ W₁.smul_mem (D : ℚ) hv₁
  have hα₂ : (fun i ↦ (α i : ℚ)) ∈ W₂ := (dualTorusSubgroup_le_torusCharKer_iff W₂ α).mp <|
    hle.trans fun g hg ↦ (mem_dualTorusSubgroup_iff W₁ g).mp hg α hα₁
  have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have hv₂ := W₂.smul_mem (D : ℚ)⁻¹ (hα ▸ hα₂)
  rwa [inv_smul_smul₀ hDq] at hv₂

/-- Different rational character subspaces determine distinct closed subgroups of
`UnitAddTorus (Fin r)`. -/
theorem dualTorusSubgroup_injective : Function.Injective (dualTorusSubgroup (r := r)) :=
  fun W₁ W₂ h ↦ le_antisymm ((dualTorusSubgroup_le_iff W₁ W₂).mp h.ge)
    ((dualTorusSubgroup_le_iff W₂ W₁).mp h.le)

/-- The codimension of the connected subgroup dual to `W` inside the `r`-torus, equal to
`Module.finrank ℚ W`. -/
def torusCodim (W : Submodule ℚ (Fin r → ℚ)) : ℕ := Module.finrank ℚ W

theorem torusCodim_def (W : Submodule ℚ (Fin r → ℚ)) : torusCodim W = Module.finrank ℚ W := rfl

/-- The dimension of the connected subgroup dual to `W` inside the `r`-torus, equal to
`r - Module.finrank ℚ W`. -/
def torusDim (W : Submodule ℚ (Fin r → ℚ)) : ℕ := r - Module.finrank ℚ W

theorem torusDim_def (W : Submodule ℚ (Fin r → ℚ)) : torusDim W = r - Module.finrank ℚ W := rfl

/-- The codimension of any dual torus subgroup is at most the ambient torus rank `r`. -/
theorem torusCodim_le (W : Submodule ℚ (Fin r → ℚ)) : torusCodim W ≤ r := by
  simpa [torusCodim, Module.finrank_fin_fun] using Submodule.finrank_le W

/-- Dimension and codimension of a dual torus subgroup sum to the ambient rank `r`. -/
theorem torusDim_add_torusCodim (W : Submodule ℚ (Fin r → ℚ)) : torusDim W + torusCodim W = r :=
  Nat.sub_add_cancel (torusCodim_le W)

/-- Codimension and dimension of a dual torus subgroup sum to the ambient rank `r`. -/
theorem torusCodim_add_torusDim (W : Submodule ℚ (Fin r → ℚ)) : torusCodim W + torusDim W = r := by
  rw [add_comm, torusDim_add_torusCodim]

@[simp] theorem torusCodim_bot : torusCodim (⊥ : Submodule ℚ (Fin r → ℚ)) = 0 := by
  simp [torusCodim]

@[simp] theorem torusCodim_top : torusCodim (⊤ : Submodule ℚ (Fin r → ℚ)) = r := by
  simp [torusCodim, finrank_top]

@[simp] theorem torusDim_bot : torusDim (⊥ : Submodule ℚ (Fin r → ℚ)) = r := by simp [torusDim]

@[simp] theorem torusDim_top : torusDim (⊤ : Submodule ℚ (Fin r → ℚ)) = 0 := by
  simp [torusDim, finrank_top]

theorem torusCodim_mono : Monotone (torusCodim (r := r)) := fun _ _ h ↦ Submodule.finrank_mono h

theorem torusCodim_strictMono : StrictMono (torusCodim (r := r)) :=
  fun _ _ h ↦ Submodule.finrank_lt_finrank_of_lt h

theorem torusDim_antitone : Antitone (torusDim (r := r)) :=
  fun _ _ h ↦ Nat.sub_le_sub_left (torusCodim_mono h) r

/-- `IsCotoralOne W_H W_K` asserts that the connected subgroup `K` dual to `W_K` is a
codimension-`1` connected subgroup of the connected subgroup `H` dual to `W_H`, i.e.
`W_H ≤ W_K` and `torusCodim W_K = torusCodim W_H + 1`. -/
def IsCotoralOne (W_H W_K : Submodule ℚ (Fin r → ℚ)) : Prop :=
  W_H ≤ W_K ∧ torusCodim W_K = torusCodim W_H + 1

@[simp, grind =] theorem isCotoralOne_iff (W_H W_K : Submodule ℚ (Fin r → ℚ)) :
    IsCotoralOne W_H W_K ↔ W_H ≤ W_K ∧ torusCodim W_K = torusCodim W_H + 1 := Iff.rfl

theorem IsCotoralOne.le {W_H W_K : Submodule ℚ (Fin r → ℚ)} (h : IsCotoralOne W_H W_K) :
    W_H ≤ W_K := h.1

theorem IsCotoralOne.lt {W_H W_K : Submodule ℚ (Fin r → ℚ)} (h : IsCotoralOne W_H W_K) :
    W_H < W_K := lt_of_le_of_ne h.1 (by rintro rfl; have := h.2; omega)

theorem IsCotoralOne.torusDim_eq {W_H W_K : Submodule ℚ (Fin r → ℚ)} (h : IsCotoralOne W_H W_K) :
    torusDim W_H = torusDim W_K + 1 := by
  have := torusDim_add_torusCodim W_H
  have := torusDim_add_torusCodim W_K
  have := h.2
  omega

/-- Every strict inclusion `W_H < W_K` of rational character subspaces factors through a
cotoral-one step `IsCotoralOne W_H W_M` with `W_M ≤ W_K`. -/
theorem exists_cotoralOne_between_of_lt {W_H W_K : Submodule ℚ (Fin r → ℚ)} (h : W_H < W_K) :
    ∃ W_M, IsCotoralOne W_H W_M ∧ W_M ≤ W_K := by
  obtain ⟨v, hvK, hvH⟩ := IsConcreteLE.exists_of_lt h
  have hv0 : v ≠ 0 := fun hv ↦ hvH (hv ▸ W_H.zero_mem)
  refine ⟨W_H ⊔ Submodule.span ℚ {v}, ⟨le_sup_left, ?_⟩,
    sup_le h.le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvK))⟩
  have hinf : W_H ⊓ Submodule.span ℚ {v} = ⊥ := by
    rw [eq_bot_iff]
    intro x ⟨hxH, hxv⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxv
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd (by simpa [smul_smul, hc] using W_H.smul_mem c⁻¹ hxH) hvH
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq W_H (Submodule.span ℚ {v})
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hv0] at hsum
  exact hsum

/-- The rational dot-product orthogonal complement `{v | ∀ w ∈ W, ∑ i, v i * w i = 0}` of a
`ℚ`-subspace `W ≤ (Fin r → ℚ)`. -/
def torusDualSubspace (W : Submodule ℚ (Fin r → ℚ)) : Submodule ℚ (Fin r → ℚ) where
  carrier := {v | ∀ w ∈ W, ∑ i, v i * w i = 0}
  zero_mem' w _ := by simp
  add_mem' {u v} hu hv w hw := by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; rw [hu w hw, hv w hw, add_zero]
  smul_mem' c {v} hv w hw := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; rw [hv w hw, mul_zero]

@[simp, grind =] theorem mem_torusDualSubspace_iff (W : Submodule ℚ (Fin r → ℚ)) (v : Fin r → ℚ) :
    v ∈ torusDualSubspace W ↔ ∀ w ∈ W, ∑ i, v i * w i = 0 := Iff.rfl

theorem torusDualSubspace_antitone : Antitone (torusDualSubspace (r := r)) :=
  fun _ _ hW _ hv w hw ↦ hv w (hW hw)

@[simp] theorem torusDualSubspace_bot : torusDualSubspace (⊥ : Submodule ℚ (Fin r → ℚ)) = ⊤ := by
  ext v; simp

@[simp] theorem torusDualSubspace_top : torusDualSubspace (⊤ : Submodule ℚ (Fin r → ℚ)) = ⊥ := by
  ext v
  simp only [mem_torusDualSubspace_iff, Submodule.mem_top, forall_true_left, Submodule.mem_bot]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun hv w ↦ by simp [hv]⟩
  classical simpa [Pi.single_apply] using h (Pi.single i 1)

private def dotDualEquiv (r : ℕ) : (Fin r → ℚ) ≃ₗ[ℚ] Module.Dual ℚ (Fin r → ℚ) where
  toFun v :=
    { toFun := fun w ↦ ∑ i, v i * w i
      map_add' := fun w₁ w₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by simp [mul_left_comm, Finset.mul_sum] }
  map_add' u v := LinearMap.ext fun w ↦ by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := LinearMap.ext fun w ↦ by simp [mul_assoc, Finset.mul_sum]
  invFun f := fun i ↦ f (Pi.single i 1)
  left_inv v := funext fun i ↦ by classical simp [Pi.single_apply]
  right_inv f := LinearMap.ext fun w ↦ by
    classical
    change (∑ i, f (Pi.single i 1) * w i) = f w
    have hdecomp : w = ∑ i : Fin r, w i • Pi.single i (1 : ℚ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hdecomp]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- Rational dot-product duality swaps codimension and dimension:
`torusCodim (torusDualSubspace W) = torusDim W`. -/
theorem torusCodim_torusDualSubspace (W : Submodule ℚ (Fin r → ℚ)) :
    torusCodim (torusDualSubspace W) = torusDim W := by
  have hcomap : torusDualSubspace W = W.dualAnnihilator.comap (dotDualEquiv r).toLinearMap := by
    ext v; simp [Submodule.mem_dualAnnihilator, dotDualEquiv]
  have hfin : Module.finrank ℚ (torusDualSubspace W) = Module.finrank ℚ W.dualAnnihilator := by
    rw [hcomap]
    exact LinearEquiv.finrank_eq (LinearEquiv.ofSubmodule' (dotDualEquiv r) W.dualAnnihilator)
  have hsum := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [Module.finrank_fin_fun] at hsum
  rw [torusCodim, hfin, torusDim]
  omega

/-- Rational dot-product duality is an involution: `torusDualSubspace (torusDualSubspace W) = W`. -/
theorem torusDualSubspace_involutive (W : Submodule ℚ (Fin r → ℚ)) :
    torusDualSubspace (torusDualSubspace W) = W := by
  have hle : W ≤ torusDualSubspace (torusDualSubspace W) :=
    fun w hw v hv ↦ by simpa [mul_comm] using hv w hw
  have hfin :
      Module.finrank ℚ (torusDualSubspace (torusDualSubspace W)) = Module.finrank ℚ W := by
    have h1 := torusCodim_torusDualSubspace (torusDualSubspace W)
    have h2 := torusCodim_torusDualSubspace W
    have hle' := torusCodim_le W
    simp only [torusCodim, torusDim] at h1 h2 hle'
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hfin.symm).symm

/-- Rational dot-product duality sends dimension to codimension. -/
theorem torusDim_torusDualSubspace (W : Submodule ℚ (Fin r → ℚ)) :
    torusDim (torusDualSubspace W) = torusCodim W := by
  have := torusDim_add_torusCodim (torusDualSubspace W)
  have := torusCodim_torusDualSubspace W
  have := torusDim_add_torusCodim W
  omega

/-- Rational dot-product duality as an explicit involutive equivalence on rational character
subspaces of `Fin r → ℚ`. -/
def torusDualSubspaceEquiv : Submodule ℚ (Fin r → ℚ) ≃ Submodule ℚ (Fin r → ℚ) where
  toFun := torusDualSubspace
  invFun := torusDualSubspace
  left_inv := torusDualSubspace_involutive
  right_inv := torusDualSubspace_involutive

@[simp, grind =] theorem torusDualSubspaceEquiv_apply (W : Submodule ℚ (Fin r → ℚ)) :
    torusDualSubspaceEquiv W = torusDualSubspace W := rfl

@[simp, grind =] theorem torusDualSubspaceEquiv_symm_apply (W : Submodule ℚ (Fin r → ℚ)) :
    torusDualSubspaceEquiv.symm W = torusDualSubspace W := rfl

/-- For any `c ≤ r`, rational dot-product duality restricts to an explicit bijection between
codimension-`c` and codimension-`(r - c)` rational character subspaces. -/
def torusDualSubspaceCodimEquiv {c : ℕ} (hc : c ≤ r) :
    {W : Submodule ℚ (Fin r → ℚ) // torusCodim W = c} ≃
      {W : Submodule ℚ (Fin r → ℚ) // torusCodim W = r - c} where
  toFun W := ⟨torusDualSubspace W.1, by
    rw [torusCodim_torusDualSubspace, torusDim_def, ← torusCodim_def, W.2]⟩
  invFun W := ⟨torusDualSubspace W.1, by
    rw [torusCodim_torusDualSubspace, torusDim_def, ← torusCodim_def, W.2]; omega⟩
  left_inv W := Subtype.ext (torusDualSubspace_involutive W.1)
  right_inv W := Subtype.ext (torusDualSubspace_involutive W.1)

@[simp, grind =] theorem torusDualSubspaceCodimEquiv_apply {c : ℕ} (hc : c ≤ r)
    (W : {W : Submodule ℚ (Fin r → ℚ) // torusCodim W = c}) :
    (torusDualSubspaceCodimEquiv hc W).1 = torusDualSubspace W.1 := rfl

@[simp, grind =] theorem torusDualSubspaceCodimEquiv_symm_apply {c : ℕ} (hc : c ≤ r)
    (W : {W : Submodule ℚ (Fin r → ℚ) // torusCodim W = r - c}) :
    ((torusDualSubspaceCodimEquiv hc).symm W).1 = torusDualSubspace W.1 := rfl

end TorusCharacters

/-! ### 2. Complex Virtual Representations and Fixed-Point Dimension Functions -/

/-- A complex virtual representation of the compact `r`-torus, encoded by its finitely supported
integer character multiplicity function `(Fin r → ℤ) →₀ ℤ`. -/
abbrev TorusVirtualRep (r : ℕ) := (Fin r → ℤ) →₀ ℤ

namespace TorusVirtualRep

variable {r : ℕ}

/-- A virtual representation `U` is actual if every character multiplicity is nonnegative. -/
def IsActual (U : TorusVirtualRep r) : Prop := ∀ α, 0 ≤ U α

@[simp, grind =] theorem isActual_iff (U : TorusVirtualRep r) :
    U.IsActual ↔ ∀ α, 0 ≤ U α := Iff.rfl

theorem isActual_zero : (0 : TorusVirtualRep r).IsActual := fun _ ↦ le_rfl

theorem IsActual.add {U V : TorusVirtualRep r} (hU : U.IsActual) (hV : V.IsActual) :
    (U + V).IsActual := fun α ↦ add_nonneg (hU α) (hV α)

theorem isActual_single_iff (α : Fin r → ℤ) (m : ℤ) :
    IsActual (Finsupp.single α m) ↔ 0 ≤ m := by
  classical
  refine ⟨fun h ↦ by simpa using h α, fun hm β ↦ ?_⟩
  by_cases hβα : α = β
  · subst hβα; simpa using hm
  · simp [Finsupp.single_eq_of_ne (Ne.symm hβα)]

/-- The positive (actual) part of a complex virtual representation `U`. -/
def posPart (U : TorusVirtualRep r) : TorusVirtualRep r :=
  U.mapRange (fun m ↦ max m 0) (by simp)

/-- The negative (actual) part of a complex virtual representation `U`. -/
def negPart (U : TorusVirtualRep r) : TorusVirtualRep r :=
  U.mapRange (fun m ↦ max (-m) 0) (by simp)

@[simp, grind =] theorem posPart_apply (U : TorusVirtualRep r) (α : Fin r → ℤ) :
    U.posPart α = max (U α) 0 := rfl

@[simp, grind =] theorem negPart_apply (U : TorusVirtualRep r) (α : Fin r → ℤ) :
    U.negPart α = max (-U α) 0 := rfl

theorem isActual_posPart (U : TorusVirtualRep r) : U.posPart.IsActual :=
  fun α ↦ le_max_right (U α) 0

theorem isActual_negPart (U : TorusVirtualRep r) : U.negPart.IsActual :=
  fun α ↦ le_max_right (-U α) 0

/-- Every complex virtual representation decomposes as the difference `U.posPart - U.negPart` of
two actual representations. -/
theorem posPart_sub_negPart (U : TorusVirtualRep r) : U.posPart - U.negPart = U := by
  ext α; simp only [Finsupp.sub_apply, posPart_apply, negPart_apply]; omega

/-- A virtual representation `U` has no trivial summand when the multiplicity of the trivial
character `0` vanishes (`U^G = 0`). -/
def HasNoTrivialSummand (U : TorusVirtualRep r) : Prop := U 0 = 0

@[simp, grind =] theorem hasNoTrivialSummand_iff (U : TorusVirtualRep r) :
    U.HasNoTrivialSummand ↔ U 0 = 0 := Iff.rfl

/-- The complex fixed-point virtual dimension `dim_ℂ U^H` of `U` at the connected subgroup `H`
dual to `W : Submodule ℚ (Fin r → ℚ)`. -/
def complexFixedDim (U : TorusVirtualRep r) (W : Submodule ℚ (Fin r → ℚ)) : ℤ :=
  U.sum fun α m ↦ @ite _ ((fun i ↦ (α i : ℚ)) ∈ W) (Classical.dec _) m 0

theorem complexFixedDim_def (U : TorusVirtualRep r) (W : Submodule ℚ (Fin r → ℚ)) :
    U.complexFixedDim W =
      U.sum fun α m ↦ @ite _ ((fun i ↦ (α i : ℚ)) ∈ W) (Classical.dec _) m 0 := rfl

/-- The real fixed-point virtual dimension `dim_ℝ U^H = 2 * dim_ℂ U^H`. -/
def realFixedDim (U : TorusVirtualRep r) (W : Submodule ℚ (Fin r → ℚ)) : ℤ :=
  2 * U.complexFixedDim W

@[simp, grind =] theorem realFixedDim_eq (U : TorusVirtualRep r) (W : Submodule ℚ (Fin r → ℚ)) :
    U.realFixedDim W = 2 * U.complexFixedDim W := rfl

@[simp] theorem complexFixedDim_zero (W : Submodule ℚ (Fin r → ℚ)) :
    (0 : TorusVirtualRep r).complexFixedDim W = 0 := by simp [complexFixedDim]

@[simp] theorem complexFixedDim_add (U V : TorusVirtualRep r) (W : Submodule ℚ (Fin r → ℚ)) :
    (U + V).complexFixedDim W = U.complexFixedDim W + V.complexFixedDim W := by
  simp only [complexFixedDim]
  exact Finsupp.sum_add_index' (fun _ ↦ by split_ifs <;> rfl) (fun _ _ _ ↦ by split_ifs <;> simp)

@[simp] theorem complexFixedDim_neg (U : TorusVirtualRep r) (W : Submodule ℚ (Fin r → ℚ)) :
    (-U).complexFixedDim W = -U.complexFixedDim W := by
  have h := complexFixedDim_add U (-U) W
  rw [add_neg_cancel, complexFixedDim_zero] at h; linarith

@[simp] theorem complexFixedDim_sub (U V : TorusVirtualRep r) (W : Submodule ℚ (Fin r → ℚ)) :
    (U - V).complexFixedDim W = U.complexFixedDim W - V.complexFixedDim W := by
  rw [sub_eq_add_neg, complexFixedDim_add, complexFixedDim_neg, ← sub_eq_add_neg]

@[simp] theorem complexFixedDim_smul (k : ℤ) (U : TorusVirtualRep r)
    (W : Submodule ℚ (Fin r → ℚ)) : (k • U).complexFixedDim W = k * U.complexFixedDim W := by
  simp only [complexFixedDim, Finsupp.sum]
  rw [Finset.mul_sum, Finset.sum_subset Finsupp.support_smul]
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp
  · intro α _ hα
    rw [Finsupp.notMem_support_iff] at hα; simp [hα]

theorem complexFixedDim_single (α : Fin r → ℤ) (m : ℤ) (W : Submodule ℚ (Fin r → ℚ))
    [Decidable ((fun i ↦ (α i : ℚ)) ∈ W)] :
    complexFixedDim (Finsupp.single α m) W = if (fun i ↦ (α i : ℚ)) ∈ W then m else 0 := by
  simp only [complexFixedDim]
  rw [Finsupp.sum_single_index (by split_ifs <;> rfl)]
  by_cases h : (fun i ↦ (α i : ℚ)) ∈ W <;> simp [h]

@[simp] theorem complexFixedDim_single_of_mem {α : Fin r → ℤ} {W : Submodule ℚ (Fin r → ℚ)}
    (h : (fun i ↦ (α i : ℚ)) ∈ W) (m : ℤ) : complexFixedDim (Finsupp.single α m) W = m := by
  classical rw [complexFixedDim_single, ite_eq_left h]

@[simp] theorem complexFixedDim_single_of_notMem {α : Fin r → ℤ} {W : Submodule ℚ (Fin r → ℚ)}
    (h : (fun i ↦ (α i : ℚ)) ∉ W) (m : ℤ) : complexFixedDim (Finsupp.single α m) W = 0 := by
  classical rw [complexFixedDim_single, ite_eq_right h]

@[simp] theorem complexFixedDim_bot (U : TorusVirtualRep r) :
    U.complexFixedDim (⊥ : Submodule ℚ (Fin r → ℚ)) = U 0 := by
  classical
  simp only [complexFixedDim, Finsupp.sum]
  have hite : ∀ α : Fin r → ℤ,
      @ite ℤ ((fun i ↦ (α i : ℚ)) ∈ (⊥ : Submodule ℚ (Fin r → ℚ))) (Classical.dec _) (U α) 0 =
        if α = 0 then U α else 0 := by
    intro α
    have hiff : (fun i ↦ (α i : ℚ)) ∈ (⊥ : Submodule ℚ (Fin r → ℚ)) ↔ α = 0 := by
      simp [funext_iff]
    by_cases h0 : α = 0
    · rw [ite_eq_left (hiff.mpr h0), ite_eq_left h0]
    · rw [ite_eq_right (mt hiff.mp h0), ite_eq_right h0]
  simp_rw [hite]
  by_cases h0 : (0 : Fin r → ℤ) ∈ U.support
  · rw [Finset.sum_ite_eq' U.support 0 U, ite_eq_left h0]
  · rw [Finset.sum_ite_eq' U.support 0 U, ite_eq_right h0, Finsupp.notMem_support_iff.mp h0]

@[simp] theorem complexFixedDim_top (U : TorusVirtualRep r) :
    U.complexFixedDim (⊤ : Submodule ℚ (Fin r → ℚ)) = U.sum fun _ m ↦ m := by
  simp [complexFixedDim]

/-- Actual representations have nonnegative complex fixed-point dimension at every subgroup. -/
theorem complexFixedDim_nonneg_of_isActual {U : TorusVirtualRep r} (hU : U.IsActual)
    (W : Submodule ℚ (Fin r → ℚ)) : 0 ≤ U.complexFixedDim W := by
  simp only [complexFixedDim, Finsupp.sum]
  exact Finset.sum_nonneg fun α _ ↦ by split_ifs <;> [exact hU α; exact le_rfl]

/-- For an actual representation `U`, complex fixed-point dimension is monotone in the character
subspace `W` (equivalently antitone in the connected subgroup `H = W^⊥`). -/
theorem complexFixedDim_mono_of_isActual {U : TorusVirtualRep r} (hU : U.IsActual)
    {W₁ W₂ : Submodule ℚ (Fin r → ℚ)} (hW : W₁ ≤ W₂) :
    U.complexFixedDim W₁ ≤ U.complexFixedDim W₂ := by
  simp only [complexFixedDim, Finsupp.sum]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  by_cases h₁ : (fun i ↦ (α i : ℚ)) ∈ W₁
  · simp [h₁, hW h₁]
  · by_cases h₂ : (fun i ↦ (α i : ℚ)) ∈ W₂
    · simp [h₁, h₂, hU α]
    · simp [h₁, h₂]

/-- A virtual representation `U` has effective fixed-point dimensions if `0 ≤ U.complexFixedDim W`
for every rational character subspace `W`. -/
def IsEffectiveDim (U : TorusVirtualRep r) : Prop :=
  ∀ W : Submodule ℚ (Fin r → ℚ), 0 ≤ U.complexFixedDim W

@[simp, grind =] theorem isEffectiveDim_iff (U : TorusVirtualRep r) :
    U.IsEffectiveDim ↔ ∀ W : Submodule ℚ (Fin r → ℚ), 0 ≤ U.complexFixedDim W := Iff.rfl

theorem IsActual.isEffectiveDim {U : TorusVirtualRep r} (hU : U.IsActual) : U.IsEffectiveDim :=
  fun W ↦ complexFixedDim_nonneg_of_isActual hU W

theorem isEffectiveDim_zero : (0 : TorusVirtualRep r).IsEffectiveDim :=
  isActual_zero.isEffectiveDim

theorem IsEffectiveDim.add {U V : TorusVirtualRep r} (hU : U.IsEffectiveDim)
    (hV : V.IsEffectiveDim) : (U + V).IsEffectiveDim :=
  fun W ↦ by rw [complexFixedDim_add]; exact add_nonneg (hU W) (hV W)

theorem IsEffectiveDim.nonneg_zero {U : TorusVirtualRep r} (hU : U.IsEffectiveDim) : 0 ≤ U 0 := by
  simpa using hU ⊥

/-- The complex fixed-point virtual dimension `dim_ℂ U^K` of `U` at an arbitrary subgroup
`K : AddSubgroup (UnitAddTorus (Fin r))`. -/
def complexFixedDimSubgroup (U : TorusVirtualRep r)
    (K : AddSubgroup (UnitAddTorus (Fin r))) : ℤ :=
  U.sum fun α m ↦ @ite _ (K ≤ torusCharKer α) (Classical.dec _) m 0

theorem complexFixedDimSubgroup_def (U : TorusVirtualRep r)
    (K : AddSubgroup (UnitAddTorus (Fin r))) :
    U.complexFixedDimSubgroup K =
      U.sum fun α m ↦ @ite _ (K ≤ torusCharKer α) (Classical.dec _) m 0 := rfl

/-- The real fixed-point virtual dimension `dim_ℝ U^K = 2 * dim_ℂ U^K` at an arbitrary subgroup
`K : AddSubgroup (UnitAddTorus (Fin r))`. -/
def realFixedDimSubgroup (U : TorusVirtualRep r)
    (K : AddSubgroup (UnitAddTorus (Fin r))) : ℤ :=
  2 * U.complexFixedDimSubgroup K

@[simp, grind =] theorem realFixedDimSubgroup_eq (U : TorusVirtualRep r)
    (K : AddSubgroup (UnitAddTorus (Fin r))) :
    U.realFixedDimSubgroup K = 2 * U.complexFixedDimSubgroup K := rfl

/-- At the connected subgroup `dualTorusSubgroup W`, subgroup fixed-point dimension agrees with
`complexFixedDim W`. -/
@[simp] theorem complexFixedDimSubgroup_dualTorusSubgroup (U : TorusVirtualRep r)
    (W : Submodule ℚ (Fin r → ℚ)) :
    U.complexFixedDimSubgroup (dualTorusSubgroup W) = U.complexFixedDim W := by
  classical
  simp only [complexFixedDimSubgroup, complexFixedDim, Finsupp.sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases hα : (fun i ↦ (α i : ℚ)) ∈ W
  · rw [ite_eq_left ((dualTorusSubgroup_le_torusCharKer_iff W α).mpr hα), ite_eq_left hα]
  · rw [ite_eq_right (mt (dualTorusSubgroup_le_torusCharKer_iff W α).mp hα), ite_eq_right hα]

theorem realFixedDimSubgroup_dualTorusSubgroup (U : TorusVirtualRep r)
    (W : Submodule ℚ (Fin r → ℚ)) :
    U.realFixedDimSubgroup (dualTorusSubgroup W) = U.realFixedDim W := by
  simp [realFixedDimSubgroup, realFixedDim]

@[simp] theorem complexFixedDimSubgroup_zero (K : AddSubgroup (UnitAddTorus (Fin r))) :
    (0 : TorusVirtualRep r).complexFixedDimSubgroup K = 0 := by
  simp [complexFixedDimSubgroup]

@[simp] theorem complexFixedDimSubgroup_add (U V : TorusVirtualRep r)
    (K : AddSubgroup (UnitAddTorus (Fin r))) :
    (U + V).complexFixedDimSubgroup K =
      U.complexFixedDimSubgroup K + V.complexFixedDimSubgroup K := by
  simp only [complexFixedDimSubgroup]
  exact Finsupp.sum_add_index' (fun _ ↦ by split_ifs <;> rfl) (fun _ _ _ ↦ by split_ifs <;> simp)

@[simp] theorem complexFixedDimSubgroup_neg (U : TorusVirtualRep r)
    (K : AddSubgroup (UnitAddTorus (Fin r))) :
    (-U).complexFixedDimSubgroup K = -U.complexFixedDimSubgroup K := by
  have h := complexFixedDimSubgroup_add U (-U) K
  rw [add_neg_cancel, complexFixedDimSubgroup_zero] at h; linarith

@[simp] theorem complexFixedDimSubgroup_sub (U V : TorusVirtualRep r)
    (K : AddSubgroup (UnitAddTorus (Fin r))) :
    (U - V).complexFixedDimSubgroup K =
      U.complexFixedDimSubgroup K - V.complexFixedDimSubgroup K := by
  rw [sub_eq_add_neg, complexFixedDimSubgroup_add, complexFixedDimSubgroup_neg, ← sub_eq_add_neg]

theorem complexFixedDimSubgroup_single (α : Fin r → ℤ) (m : ℤ)
    (K : AddSubgroup (UnitAddTorus (Fin r))) [Decidable (K ≤ torusCharKer α)] :
    complexFixedDimSubgroup (Finsupp.single α m) K = if K ≤ torusCharKer α then m else 0 := by
  simp only [complexFixedDimSubgroup]
  rw [Finsupp.sum_single_index (by split_ifs <;> rfl)]
  by_cases h : K ≤ torusCharKer α <;> simp [h]

@[simp] theorem complexFixedDimSubgroup_single_of_le {α : Fin r → ℤ}
    {K : AddSubgroup (UnitAddTorus (Fin r))} (h : K ≤ torusCharKer α) (m : ℤ) :
    complexFixedDimSubgroup (Finsupp.single α m) K = m := by
  classical rw [complexFixedDimSubgroup_single, ite_eq_left h]

@[simp] theorem complexFixedDimSubgroup_single_of_not_le {α : Fin r → ℤ}
    {K : AddSubgroup (UnitAddTorus (Fin r))} (h : ¬ K ≤ torusCharKer α) (m : ℤ) :
    complexFixedDimSubgroup (Finsupp.single α m) K = 0 := by
  classical rw [complexFixedDimSubgroup_single, ite_eq_right h]

@[simp] theorem complexFixedDimSubgroup_bot (U : TorusVirtualRep r) :
    U.complexFixedDimSubgroup ⊥ = U.sum fun _ m ↦ m := by
  simp [complexFixedDimSubgroup]

@[simp] theorem complexFixedDimSubgroup_top (U : TorusVirtualRep r) :
    U.complexFixedDimSubgroup ⊤ = U 0 := by
  rw [← dualTorusSubgroup_bot, complexFixedDimSubgroup_dualTorusSubgroup, complexFixedDim_bot]

/-- Actual representations have nonnegative complex fixed-point dimension at every subgroup. -/
theorem complexFixedDimSubgroup_nonneg_of_isActual {U : TorusVirtualRep r} (hU : U.IsActual)
    (K : AddSubgroup (UnitAddTorus (Fin r))) : 0 ≤ U.complexFixedDimSubgroup K := by
  simp only [complexFixedDimSubgroup, Finsupp.sum]
  exact Finset.sum_nonneg fun α _ ↦ by split_ifs <;> [exact hU α; exact le_rfl]

/-- For an actual representation `U`, subgroup fixed-point dimension is antitone in the subgroup
`K` (`K₁ ≤ K₂ → dim_ℂ U^{K₂} ≤ dim_ℂ U^{K₁}`). -/
theorem complexFixedDimSubgroup_antitone_of_isActual {U : TorusVirtualRep r} (hU : U.IsActual)
    {K₁ K₂ : AddSubgroup (UnitAddTorus (Fin r))} (hK : K₁ ≤ K₂) :
    U.complexFixedDimSubgroup K₂ ≤ U.complexFixedDimSubgroup K₁ := by
  simp only [complexFixedDimSubgroup, Finsupp.sum]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  by_cases h₂ : K₂ ≤ torusCharKer α
  · simp [h₂, hK.trans h₂]
  · by_cases h₁ : K₁ ≤ torusCharKer α
    · simp [h₁, h₂, hU α]
    · simp [h₁, h₂]

/-- A virtual representation `U` has effective fixed-point dimensions at all subgroups if
`0 ≤ U.complexFixedDimSubgroup K` for every `K : AddSubgroup (UnitAddTorus (Fin r))`. -/
def IsEffectiveSubgroupDim (U : TorusVirtualRep r) : Prop :=
  ∀ K : AddSubgroup (UnitAddTorus (Fin r)), 0 ≤ U.complexFixedDimSubgroup K

@[simp, grind =] theorem isEffectiveSubgroupDim_iff (U : TorusVirtualRep r) :
    U.IsEffectiveSubgroupDim ↔
      ∀ K : AddSubgroup (UnitAddTorus (Fin r)), 0 ≤ U.complexFixedDimSubgroup K := Iff.rfl

theorem IsActual.isEffectiveSubgroupDim {U : TorusVirtualRep r} (hU : U.IsActual) :
    U.IsEffectiveSubgroupDim :=
  fun K ↦ complexFixedDimSubgroup_nonneg_of_isActual hU K

theorem IsEffectiveSubgroupDim.isEffectiveDim {U : TorusVirtualRep r}
    (hU : U.IsEffectiveSubgroupDim) : U.IsEffectiveDim :=
  fun W ↦ by simpa using hU (dualTorusSubgroup W)

theorem isEffectiveSubgroupDim_zero : (0 : TorusVirtualRep r).IsEffectiveSubgroupDim :=
  isActual_zero.isEffectiveSubgroupDim

theorem IsEffectiveSubgroupDim.add {U V : TorusVirtualRep r} (hU : U.IsEffectiveSubgroupDim)
    (hV : V.IsEffectiveSubgroupDim) : (U + V).IsEffectiveSubgroupDim :=
  fun K ↦ by rw [complexFixedDimSubgroup_add]; exact add_nonneg (hU K) (hV K)

end TorusVirtualRep

/-! ### 3. Euler Classes, Infinite-Field Subspace Avoidance, and Multiplicative Sets -/

section SubspaceAvoidance

/-- Over an infinite field `K`, a subspace `U` not contained in any member of a finite family of
subspaces `P i` (`i ∈ s`) contains a vector avoiding all `P i`. -/
theorem exists_mem_notMem_biUnion_submodule {K V ι : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] (U : Submodule K V) (s : Finset ι) (P : ι → Submodule K V)
    (hP : ∀ i ∈ s, ¬ U ≤ P i) :
    ∃ v ∈ U, ∀ i ∈ s, v ∉ P i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, U.zero_mem, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨x, hxU, hxs⟩ := ih (fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))
    by_cases hxa : x ∉ P a
    · exact ⟨x, hxU, fun i hi ↦ by
        rcases Finset.mem_insert.mp hi with rfl | hi'
        · exact hxa
        · exact hxs i hi'⟩
    · push Not at hxa
      obtain ⟨y, hyU, hya⟩ :=
        IsConcreteLE.not_le_iff_exists.mp (hP a (Finset.mem_insert_self a s))
      let bad : Set K := ⋃ i ∈ s, {c : K | y + c • x ∈ P i}
      have hbad_fin : bad.Finite := s.finite_toSet.biUnion fun i hi ↦ Set.Subsingleton.finite <|
        fun c₁ hc₁ c₂ hc₂ ↦ by
          by_contra hne
          have hsub : (c₁ - c₂) • x ∈ P i := by simpa [sub_smul] using (P i).sub_mem hc₁ hc₂
          have hne' : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hne
          exact hxs i hi (by simpa [smul_smul, hne'] using (P i).smul_mem (c₁ - c₂)⁻¹ hsub)
      obtain ⟨c, -, hc⟩ := Set.infinite_univ.exists_notMem_finite hbad_fin
      refine ⟨y + c • x, U.add_mem hyU (U.smul_mem c hxU), fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact fun hmem ↦ hya (by simpa using (P i).sub_mem hmem ((P i).smul_mem c hxa))
      · exact fun hmem ↦ hc (Set.mem_iUnion₂.mpr ⟨i, hi', hmem⟩)

end SubspaceAvoidance

section EulerClasses

variable {r : ℕ}

/-- The rational Euler class `e(α) = ∑ i, (α i : ℚ) • X i` in `H^*(BT^r; ℚ) = ℚ[x_0, ..., x_{r-1}]`
associated to an integer character `α : Fin r → ℤ`. -/
def charEulerClass (α : Fin r → ℤ) : MvPolynomial (Fin r) ℚ :=
  ∑ i, (α i : ℚ) • MvPolynomial.X i

theorem charEulerClass_apply (α : Fin r → ℤ) :
    charEulerClass α = ∑ i, (α i : ℚ) • MvPolynomial.X i := rfl

@[simp] theorem eval_charEulerClass (α : Fin r → ℤ) (x : Fin r → ℚ) :
    MvPolynomial.eval x (charEulerClass α) = ∑ i, (α i : ℚ) * x i := by
  simp [charEulerClass, map_sum, MvPolynomial.eval_X]

@[simp] theorem coeff_single_charEulerClass (α : Fin r → ℤ) (i : Fin r) :
    (charEulerClass α).coeff (Finsupp.single i 1) = (α i : ℚ) := by
  classical
  simp only [charEulerClass, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
    MvPolynomial.coeff_X, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : Finsupp.single j 1 ≠ Finsupp.single i 1 := fun h ↦
      hji ((Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).mp h)
    simp [hne]
  · exact fun hi ↦ absurd (Finset.mem_univ i) hi

@[simp] theorem charEulerClass_zero : charEulerClass (0 : Fin r → ℤ) = 0 := by
  simp [charEulerClass]

@[simp] theorem charEulerClass_add (α β : Fin r → ℤ) :
    charEulerClass (α + β) = charEulerClass α + charEulerClass β := by
  simp [charEulerClass, add_smul, Finset.sum_add_distrib]

@[simp] theorem charEulerClass_neg (α : Fin r → ℤ) :
    charEulerClass (-α) = -charEulerClass α := by
  simp [charEulerClass, Finset.sum_neg_distrib]

@[simp] theorem charEulerClass_eq_zero_iff (α : Fin r → ℤ) : charEulerClass α = 0 ↔ α = 0 := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by simp [h]⟩
  have hi := congr_arg (fun p : MvPolynomial (Fin r) ℚ ↦ p.coeff (Finsupp.single i 1)) h
  simpa using hi

/-- Every nonzero torus character has Euler class of total degree `1`. -/
theorem totalDegree_charEulerClass {α : Fin r → ℤ} (hα : α ≠ 0) :
    (charEulerClass α).totalDegree = 1 := by
  apply le_antisymm
  · rw [charEulerClass_apply]
    exact (MvPolynomial.totalDegree_finsetSum _ _).trans <| Finset.sup_le fun i _ ↦
      (MvPolynomial.totalDegree_smul_le _ _).trans (MvPolynomial.totalDegree_X i).le
  · have ⟨i, hi⟩ : ∃ i, α i ≠ 0 := by by_contra h; push Not at h; exact hα (funext h)
    have hmem : Finsupp.single i 1 ∈ (charEulerClass α).support := by
      rw [MvPolynomial.mem_support_iff, coeff_single_charEulerClass]
      exact Int.cast_ne_zero.mpr hi
    simpa using MvPolynomial.le_totalDegree hmem

/-- The multiplicative set `ℰ_H` of Euler classes of representations with `V^H = 0`, where `H`
is the connected subgroup dual to `W : Submodule ℚ (Fin r → ℚ)`. -/
def eulerSubmonoid (W : Submodule ℚ (Fin r → ℚ)) : Submonoid (MvPolynomial (Fin r) ℚ) :=
  Submonoid.closure {p | ∃ α : Fin r → ℤ, (fun i ↦ (α i : ℚ)) ∉ W ∧ p = charEulerClass α}

theorem eulerSubmonoid_def (W : Submodule ℚ (Fin r → ℚ)) :
    eulerSubmonoid W = Submonoid.closure
      {p | ∃ α : Fin r → ℤ, (fun i ↦ (α i : ℚ)) ∉ W ∧ p = charEulerClass α} := rfl

/-- If the rational cast of `α` does not lie in `W`, then `charEulerClass α ∈ eulerSubmonoid W`. -/
theorem charEulerClass_mem_eulerSubmonoid_of_notMem {W : Submodule ℚ (Fin r → ℚ)} {α : Fin r → ℤ}
    (hα : (fun i ↦ (α i : ℚ)) ∉ W) : charEulerClass α ∈ eulerSubmonoid W :=
  Submonoid.subset_closure ⟨α, hα, rfl⟩

/-- Every element of `eulerSubmonoid W` is nonzero. -/
theorem ne_zero_of_mem_eulerSubmonoid {W : Submodule ℚ (Fin r → ℚ)} {p : MvPolynomial (Fin r) ℚ}
    (hp : p ∈ eulerSubmonoid W) : p ≠ 0 := by
  refine Submonoid.closure_induction (motive := fun q _ ↦ q ≠ 0) ?_ one_ne_zero
    (fun _ _ _ _ ha hb ↦ mul_ne_zero ha hb) hp
  rintro q ⟨α, hα, rfl⟩
  rw [ne_eq, charEulerClass_eq_zero_iff]
  rintro rfl
  exact hα (by convert W.zero_mem)

/-- The Euler-class multiplicative set `eulerSubmonoid W` contains no zero element. -/
theorem zero_notMem_eulerSubmonoid (W : Submodule ℚ (Fin r → ℚ)) :
    (0 : MvPolynomial (Fin r) ℚ) ∉ eulerSubmonoid W :=
  fun h0 ↦ ne_zero_of_mem_eulerSubmonoid h0 rfl

/-- The Euler-class multiplicative set is contravariant in the character subspace `W`
(equivalently covariant in the connected subgroup `H = W^⊥`). -/
theorem eulerSubmonoid_antitone : Antitone (eulerSubmonoid (r := r)) :=
  fun _ _ hW ↦ Submonoid.closure_mono <| fun _ ⟨α, hα, hp⟩ ↦ ⟨α, fun h₁ ↦ hα (hW h₁), hp⟩

@[simp] theorem eulerSubmonoid_top : eulerSubmonoid (⊤ : Submodule ℚ (Fin r → ℚ)) = ⊥ := by
  have hempty : {p : MvPolynomial (Fin r) ℚ |
      ∃ α : Fin r → ℤ, (fun i ↦ (α i : ℚ)) ∉ (⊤ : Submodule ℚ (Fin r → ℚ)) ∧
        p = charEulerClass α} = ∅ := by ext p; simp
  rw [eulerSubmonoid, hempty, Submonoid.closure_empty]

private def charKerSubspace (α : Fin r → ℤ) : Submodule ℚ (Fin r → ℚ) where
  carrier := {v | ∑ i, (α i : ℚ) * v i = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    change ∑ i, (α i : ℚ) * (u + v) i = 0
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; rw [hu, hv, add_zero]
  smul_mem' c {v} hv := by
    change ∑ i, (α i : ℚ) * (c • v) i = 0
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← Finset.mul_sum]; rw [hv, mul_zero]

private lemma exists_list_of_mem_eulerSubmonoid {W : Submodule ℚ (Fin r → ℚ)}
    {p : MvPolynomial (Fin r) ℚ} (hp : p ∈ eulerSubmonoid W) :
    ∃ L : List (Fin r → ℤ),
      (∀ α ∈ L, (fun i ↦ (α i : ℚ)) ∉ W) ∧ p = (L.map charEulerClass).prod := by
  refine Submonoid.closure_induction
    (motive := fun q _ ↦ ∃ L : List (Fin r → ℤ),
      (∀ α ∈ L, (fun i ↦ (α i : ℚ)) ∉ W) ∧ q = (L.map charEulerClass).prod)
    ?_ ⟨[], by simp, by simp⟩ ?_ hp
  · rintro q ⟨α, hα, rfl⟩; exact ⟨[α], by simpa using hα, by simp⟩
  · rintro _ _ _ _ ⟨L₁, hL₁, rfl⟩ ⟨L₂, hL₂, rfl⟩
    refine ⟨L₁ ++ L₂, fun α hα ↦ ?_, by simp⟩
    rcases List.mem_append.mp hα with h₁ | h₂
    · exact hL₁ α h₁
    · exact hL₂ α h₂

/-- Every polynomial `p ∈ eulerSubmonoid W` is nonvanishing at some point of the dual subspace
`torusDualSubspace W`. -/
theorem exists_mem_torusDualSubspace_eval_ne_zero {W : Submodule ℚ (Fin r → ℚ)}
    {p : MvPolynomial (Fin r) ℚ} (hp : p ∈ eulerSubmonoid W) :
    ∃ v ∈ torusDualSubspace W, MvPolynomial.eval v p ≠ 0 := by
  classical
  obtain ⟨L, hL, rfl⟩ := exists_list_of_mem_eulerSubmonoid hp
  have hP : ∀ α ∈ L.toFinset, ¬ torusDualSubspace W ≤ charKerSubspace α := by
    intro α hα hle
    have hmem : (fun i ↦ (α i : ℚ)) ∈ torusDualSubspace (torusDualSubspace W) :=
      fun v hv ↦ hle hv
    rw [torusDualSubspace_involutive] at hmem
    exact hL α (List.mem_toFinset.mp hα) hmem
  obtain ⟨v, hvW, hvP⟩ := exists_mem_notMem_biUnion_submodule (torusDualSubspace W) L.toFinset
    charKerSubspace hP
  refine ⟨v, hvW, ?_⟩
  rw [map_list_prod]
  refine List.prod_ne_zero fun hq ↦ ?_
  rw [List.mem_map] at hq
  obtain ⟨r', hr', h0⟩ := hq
  rw [List.mem_map] at hr'
  obtain ⟨α, hαL, rfl⟩ := hr'
  rw [eval_charEulerClass] at h0
  exact hvP α (List.mem_toFinset.mpr hαL) h0

/-- A character Euler class `charEulerClass α` lies in `eulerSubmonoid W` if and only if the
rational cast of `α` does not lie in `W`. -/
@[simp] theorem charEulerClass_mem_eulerSubmonoid_iff (W : Submodule ℚ (Fin r → ℚ))
    (α : Fin r → ℤ) : charEulerClass α ∈ eulerSubmonoid W ↔ (fun i ↦ (α i : ℚ)) ∉ W := by
  refine ⟨fun hmem hW ↦ ?_, charEulerClass_mem_eulerSubmonoid_of_notMem⟩
  obtain ⟨v, hvW, hne⟩ := exists_mem_torusDualSubspace_eval_ne_zero hmem
  rw [eval_charEulerClass] at hne
  exact hne (by simpa [mul_comm] using hvW (fun i ↦ (α i : ℚ)) hW)

/-- Inclusion of Euler-class multiplicative sets is equivalent to reverse inclusion of rational
character subspaces. -/
theorem eulerSubmonoid_le_iff (W₁ W₂ : Submodule ℚ (Fin r → ℚ)) :
    eulerSubmonoid W₂ ≤ eulerSubmonoid W₁ ↔ W₁ ≤ W₂ := by
  refine ⟨fun hle v hv₁ ↦ ?_, fun hle ↦ eulerSubmonoid_antitone hle⟩
  by_contra hv₂
  obtain ⟨D, α, hD, hα⟩ := exists_int_clear_den v
  have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have hα₁ : (fun i ↦ (α i : ℚ)) ∈ W₁ := hα ▸ W₁.smul_mem (D : ℚ) hv₁
  have hα₂ : (fun i ↦ (α i : ℚ)) ∉ W₂ := fun hmem ↦ by
    have hv' := W₂.smul_mem (D : ℚ)⁻¹ (hα ▸ hmem)
    rw [inv_smul_smul₀ hDq] at hv'
    exact hv₂ hv'
  exact (charEulerClass_mem_eulerSubmonoid_iff W₁ α).mp
    (hle (charEulerClass_mem_eulerSubmonoid_of_notMem hα₂)) hα₁

/-- The assignment `W ↦ eulerSubmonoid W` is injective on rational character subspaces. -/
theorem eulerSubmonoid_injective : Function.Injective (eulerSubmonoid (r := r)) :=
  fun W₁ W₂ h ↦ le_antisymm ((eulerSubmonoid_le_iff W₁ W₂).mp h.ge)
    ((eulerSubmonoid_le_iff W₂ W₁).mp h.le)

/-- The rational subspace spanned by the casts of a set `S` of integer characters, dual to the
identity component of the joint kernel `⋂_{α ∈ S} ker α`. -/
def jointCharSubspace (S : Set (Fin r → ℤ)) : Submodule ℚ (Fin r → ℚ) :=
  Submodule.span ℚ ((fun (α : Fin r → ℤ) (i : Fin r) ↦ (α i : ℚ)) '' S)

theorem jointCharSubspace_def (S : Set (Fin r → ℤ)) :
    jointCharSubspace S =
      Submodule.span ℚ ((fun (α : Fin r → ℤ) (i : Fin r) ↦ (α i : ℚ)) '' S) := rfl

/-- `jointCharSubspace S ≤ W` if and only if every character in `S` has rational cast in `W`. -/
theorem jointCharSubspace_le_iff (S : Set (Fin r → ℤ)) (W : Submodule ℚ (Fin r → ℚ)) :
    jointCharSubspace S ≤ W ↔ ∀ α ∈ S, (fun i ↦ (α i : ℚ)) ∈ W := by
  rw [jointCharSubspace, Submodule.span_le, Set.image_subset_iff]; rfl

/-- A dual torus subgroup `dualTorusSubgroup W` is contained in the joint kernel `⨅ α ∈ S,
torusCharKer α` if and only if `jointCharSubspace S ≤ W`. -/
theorem dualTorusSubgroup_le_iInf_torusCharKer_iff (S : Set (Fin r → ℤ))
    (W : Submodule ℚ (Fin r → ℚ)) :
    dualTorusSubgroup W ≤ ⨅ α ∈ S, torusCharKer α ↔ jointCharSubspace S ≤ W := by
  simp only [le_iInf_iff, dualTorusSubgroup_le_torusCharKer_iff, jointCharSubspace_le_iff]

/-- The dimension of the connected joint kernel of `S` equals
`r - Module.finrank ℚ (jointCharSubspace S)`. -/
theorem torusDim_jointCharSubspace (S : Set (Fin r → ℤ)) :
    torusDim (jointCharSubspace S) = r - Module.finrank ℚ (jointCharSubspace S) := rfl

/-- The codimension of the joint kernel of a finite character set `S` is bounded by `S.card`. -/
theorem torusCodim_jointCharSubspace_le_card (S : Finset (Fin r → ℤ)) :
    torusCodim (jointCharSubspace (S : Set (Fin r → ℤ))) ≤ S.card := by
  classical
  let f : (Fin r → ℤ) → (Fin r → ℚ) := fun α i ↦ (α i : ℚ)
  have himg : f '' (S : Set (Fin r → ℤ)) = ((S.image f : Finset (Fin r → ℚ)) : Set (Fin r → ℚ)) :=
    by simp
  rw [torusCodim, jointCharSubspace, himg]
  simpa using (finrank_span_le_card (R := ℚ) (S.image f : Set (Fin r → ℚ))).trans
    (by simpa using Finset.card_image_le (s := S) (f := f))

/-- A finite product of character Euler classes lies in `eulerSubmonoid W` if and only if none of
the characters lies in `W` (equivalently `dualTorusSubgroup W` is not contained in any `ker α`). -/
theorem prod_charEulerClass_mem_eulerSubmonoid_iff (S : Finset (Fin r → ℤ))
    (W : Submodule ℚ (Fin r → ℚ)) :
    (∏ α ∈ S, charEulerClass α) ∈ eulerSubmonoid W ↔
      ∀ α ∈ S, (fun i ↦ (α i : ℚ)) ∉ W := by
  refine ⟨fun hmem α hα hαW ↦ ?_, fun hnot ↦
    prod_mem fun α hα ↦ charEulerClass_mem_eulerSubmonoid_of_notMem (hnot α hα)⟩
  obtain ⟨v, hvW, hne⟩ := exists_mem_torusDualSubspace_eval_ne_zero hmem
  rw [map_prod] at hne
  exact hne (Finset.prod_eq_zero hα <| by
    rw [eval_charEulerClass]; simpa [mul_comm] using hvW (fun i ↦ (α i : ℚ)) hαW)

end EulerClasses

/-! ### 4. Rank-1 Finite Cyclic Subgroups and the Divisor-Effectiveness Correspondence -/

section RankOneCyclic

/-- The unique finite cyclic subgroup `C_n = {x ∈ ℝ / ℤ | n • x = 0}` of order `n : ℕ+` inside
the unit circle `UnitAddCircle`. -/
def cyclicSubgroup (n : ℕ+) : AddSubgroup UnitAddCircle where
  carrier := {x : UnitAddCircle | (n : ℤ) • x = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq, smul_add] at hx hy ⊢; rw [hx, hy, add_zero]
  neg_mem' {x} hx := by
    simp only [Set.mem_ofPred_eq, smul_neg] at hx ⊢; rw [hx, neg_zero]

@[simp, grind =] theorem mem_cyclicSubgroup_iff (n : ℕ+) (x : UnitAddCircle) :
    x ∈ cyclicSubgroup n ↔ (n : ℤ) • x = 0 := Iff.rfl

theorem mem_cyclicSubgroup_iff_nsmul (n : ℕ+) (x : UnitAddCircle) :
    x ∈ cyclicSubgroup n ↔ (n : ℕ) • x = 0 := by rw [mem_cyclicSubgroup_iff, natCast_zsmul]

@[simp] theorem cyclicSubgroup_one : cyclicSubgroup 1 = ⊥ := by ext x; simp

/-- The standard generator `(1 / n : ℝ) mod ℤ` lies in `cyclicSubgroup n`. -/
theorem inv_natCast_mem_cyclicSubgroup (n : ℕ+) :
    (((1 : ℝ) / (n : ℝ)) : UnitAddCircle) ∈ cyclicSubgroup n := by
  rw [mem_cyclicSubgroup_iff_nsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr n.ne_zero)]
  exact AddCircle.coe_period 1

/-- The standard generator `(1 / n : ℝ) mod ℤ` has exact additive order `n`. -/
theorem addOrderOf_inv_natCast (n : ℕ+) :
    addOrderOf (((1 : ℝ) / (n : ℝ)) : UnitAddCircle) = (n : ℕ) := by
  simpa using AddCircle.addOrderOf_div_of_gcd_eq_one (p := (1 : ℝ)) (m := 1) (n := (n : ℕ))
    n.pos (Nat.gcd_one_left _)

/-- Inclusion of finite cyclic subgroups of `UnitAddCircle` corresponds to divisibility of orders:
`cyclicSubgroup d ≤ cyclicSubgroup n ↔ d ∣ n`. -/
theorem cyclicSubgroup_le_iff (d n : ℕ+) : cyclicSubgroup d ≤ cyclicSubgroup n ↔ d ∣ n := by
  refine ⟨fun hle ↦ ?_, fun hdvd x hx ↦ ?_⟩
  · have hmem : (((1 : ℝ) / (d : ℝ)) : UnitAddCircle) ∈ cyclicSubgroup n :=
      hle (inv_natCast_mem_cyclicSubgroup d)
    rw [mem_cyclicSubgroup_iff_nsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero,
      addOrderOf_inv_natCast] at hmem
    exact PNat.dvd_iff.mpr hmem
  · obtain ⟨k, hk⟩ := PNat.dvd_iff.mp hdvd
    rw [mem_cyclicSubgroup_iff_nsmul] at hx ⊢
    rw [hk, mul_nsmul, hx, smul_zero]

/-- Distinct positive integers determine distinct cyclic subgroups of `UnitAddCircle`. -/
theorem cyclicSubgroup_injective : Function.Injective cyclicSubgroup :=
  fun d n h ↦ PNat.eq (Nat.dvd_antisymm
    (PNat.dvd_iff.mp ((cyclicSubgroup_le_iff d n).mp h.le))
    (PNat.dvd_iff.mp ((cyclicSubgroup_le_iff n d).mp h.ge)))

/-- The `C_n`-fixed-point complex virtual dimension `∑_{n ∣ m} U m` of a rank-`1` virtual
representation `U : ℤ →₀ ℤ`. -/
def rankOneFixedDim (U : ℤ →₀ ℤ) (n : ℕ+) : ℤ :=
  U.sum fun m a ↦ if (n : ℤ) ∣ m then a else 0

theorem rankOneFixedDim_def (U : ℤ →₀ ℤ) (n : ℕ+) :
    rankOneFixedDim U n = U.sum fun m a ↦ if (n : ℤ) ∣ m then a else 0 := rfl

@[simp] theorem rankOneFixedDim_zero (n : ℕ+) : rankOneFixedDim 0 n = 0 := by simp [rankOneFixedDim]

@[simp] theorem rankOneFixedDim_add (U V : ℤ →₀ ℤ) (n : ℕ+) :
    rankOneFixedDim (U + V) n = rankOneFixedDim U n + rankOneFixedDim V n := by
  simp only [rankOneFixedDim]
  exact Finsupp.sum_add_index' (fun _ ↦ by split_ifs <;> rfl) (fun _ _ _ ↦ by split_ifs <;> simp)

@[simp] theorem rankOneFixedDim_neg (U : ℤ →₀ ℤ) (n : ℕ+) :
    rankOneFixedDim (-U) n = -rankOneFixedDim U n := by
  have h := rankOneFixedDim_add U (-U) n
  rw [add_neg_cancel, rankOneFixedDim_zero] at h; linarith

@[simp] theorem rankOneFixedDim_sub (U V : ℤ →₀ ℤ) (n : ℕ+) :
    rankOneFixedDim (U - V) n = rankOneFixedDim U n - rankOneFixedDim V n := by
  rw [sub_eq_add_neg, rankOneFixedDim_add, rankOneFixedDim_neg, ← sub_eq_add_neg]

@[simp] theorem rankOneFixedDim_single (m a : ℤ) (n : ℕ+) :
    rankOneFixedDim (Finsupp.single m a) n = if (n : ℤ) ∣ m then a else 0 := by
  simp only [rankOneFixedDim]; exact Finsupp.sum_single_index (by split_ifs <;> rfl)

/-- The principal divisor `[|m] = ∑_{d ∣ m} {d}` in `ℕ+ →₀ ℤ` supported on all positive divisors
of `m : ℕ+`. -/
def rankOnePrincipalDivisor (m : ℕ+) : ℕ+ →₀ ℤ :=
  Finsupp.onFinset
    ((Nat.divisors (m : ℕ)).attach.image fun d ↦ ⟨d.1, Nat.pos_of_mem_divisors d.2⟩)
    (fun d ↦ if (d : ℕ) ∣ (m : ℕ) then 1 else 0)
    (fun d hd ↦ by
      have hdvd : (d : ℕ) ∣ (m : ℕ) := by by_contra h; exact hd (ite_eq_right h)
      exact Finset.mem_image.mpr
        ⟨⟨(d : ℕ), Nat.mem_divisors.mpr ⟨hdvd, m.ne_zero⟩⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩)

theorem rankOnePrincipalDivisor_apply (m d : ℕ+) [Decidable (d ∣ m)] :
    rankOnePrincipalDivisor m d = if d ∣ m then 1 else 0 := by
  change (if (d : ℕ) ∣ (m : ℕ) then (1 : ℤ) else 0) = if d ∣ m then 1 else 0
  by_cases h : d ∣ m
  · rw [ite_eq_left h, ite_eq_left (PNat.dvd_iff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (mt PNat.dvd_iff.mpr h)]

@[simp] theorem rankOnePrincipalDivisor_apply_of_dvd {m d : ℕ+} (h : d ∣ m) :
    rankOnePrincipalDivisor m d = 1 := by
  classical rw [rankOnePrincipalDivisor_apply, ite_eq_left h]

@[simp] theorem rankOnePrincipalDivisor_apply_of_not_dvd {m d : ℕ+} (h : ¬ d ∣ m) :
    rankOnePrincipalDivisor m d = 0 := by
  classical rw [rankOnePrincipalDivisor_apply, ite_eq_right h]

/-- The Greenlees divisor `∑_{m ≠ 0} U(m) • [| |m| ]` in `ℕ+ →₀ ℤ` associated to a rank-`1` virtual
representation `U : ℤ →₀ ℤ`. -/
def rankOneDivisor (U : ℤ →₀ ℤ) : ℕ+ →₀ ℤ :=
  U.sum fun m a ↦
    if hm : m ≠ 0 then a • rankOnePrincipalDivisor (⟨m.natAbs, Int.natAbs_pos.mpr hm⟩ : ℕ+) else 0

theorem rankOneDivisor_def (U : ℤ →₀ ℤ) :
    rankOneDivisor U = U.sum fun m a ↦
      if hm : m ≠ 0 then
        a • rankOnePrincipalDivisor (⟨m.natAbs, Int.natAbs_pos.mpr hm⟩ : ℕ+)
      else 0 := rfl

@[simp] theorem rankOneDivisor_zero : rankOneDivisor 0 = 0 := by simp [rankOneDivisor]

@[simp] theorem rankOneDivisor_add (U V : ℤ →₀ ℤ) :
    rankOneDivisor (U + V) = rankOneDivisor U + rankOneDivisor V := by
  simp only [rankOneDivisor]
  exact Finsupp.sum_add_index' (fun _ ↦ by split_ifs <;> simp)
    (fun _ _ _ ↦ by split_ifs <;> simp [add_smul])

@[simp] theorem rankOneDivisor_neg (U : ℤ →₀ ℤ) : rankOneDivisor (-U) = -rankOneDivisor U := by
  have h := rankOneDivisor_add U (-U)
  rw [add_neg_cancel, rankOneDivisor_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

@[simp] theorem rankOneDivisor_sub (U V : ℤ →₀ ℤ) :
    rankOneDivisor (U - V) = rankOneDivisor U - rankOneDivisor V := by
  rw [sub_eq_add_neg, rankOneDivisor_add, rankOneDivisor_neg, ← sub_eq_add_neg]

@[simp] theorem rankOneDivisor_single_zero (a : ℤ) : rankOneDivisor (Finsupp.single 0 a) = 0 := by
  simp [rankOneDivisor]

theorem rankOneDivisor_single_of_ne_zero {m : ℤ} (hm : m ≠ 0) (a : ℤ) :
    rankOneDivisor (Finsupp.single m a) =
      a • rankOnePrincipalDivisor (⟨m.natAbs, Int.natAbs_pos.mpr hm⟩ : ℕ+) := by
  simp only [rankOneDivisor]
  rw [Finsupp.sum_single_index (by split_ifs; simp), dite_eq_left hm]

/-- For any rank-`1` virtual representation `U`, the `C_n`-fixed-point dimension equals the trivial
multiplicity `U 0` plus the `n`-th coefficient of `rankOneDivisor U`. -/
theorem rankOneFixedDim_eq_apply_zero_add_rankOneDivisor (U : ℤ →₀ ℤ) (n : ℕ+) :
    rankOneFixedDim U n = U 0 + rankOneDivisor U n := by
  classical
  rw [rankOneFixedDim, rankOneDivisor, Finsupp.sum_apply]
  simp only [Finsupp.sum]
  have hterm : ∀ m ∈ U.support,
      (if (n : ℤ) ∣ m then U m else 0) =
        (if m = 0 then U m else 0) +
          (if hm : m ≠ 0 then
            U m • rankOnePrincipalDivisor (⟨m.natAbs, Int.natAbs_pos.mpr hm⟩ : ℕ+) else 0) n := by
    intro m _
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte, zero_add, dite_eq_left hm, Finsupp.smul_apply, smul_eq_mul]
      let mPos : ℕ+ := ⟨m.natAbs, Int.natAbs_pos.mpr hm⟩
      change (if (n : ℤ) ∣ m then U m else 0) = U m * rankOnePrincipalDivisor mPos n
      rw [rankOnePrincipalDivisor_apply]
      have hdvd : (n : ℤ) ∣ m ↔ n ∣ mPos := by rw [PNat.dvd_iff]; exact Int.natCast_dvd
      by_cases h : (n : ℤ) ∣ m
      · rw [ite_eq_left h, ite_eq_left (hdvd.mp h), mul_one]
      · rw [ite_eq_right h, ite_eq_right (mt hdvd.mpr h), mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  by_cases h0 : (0 : ℤ) ∈ U.support
  · rw [Finset.sum_ite_eq' U.support 0 U, ite_eq_left h0]
  · rw [Finset.sum_ite_eq' U.support 0 U, ite_eq_right h0, Finsupp.notMem_support_iff.mp h0]

/-- Exact coefficient identity for rank-`1` virtual representations with `U 0 = 0`: the `n`-th
coefficient of `rankOneDivisor U` equals the `C_n`-fixed-point dimension `rankOneFixedDim U n`. -/
theorem rankOneDivisor_apply (U : ℤ →₀ ℤ) (hU : U 0 = 0) (n : ℕ+) :
    rankOneDivisor U n = rankOneFixedDim U n := by
  rw [rankOneFixedDim_eq_apply_zero_add_rankOneDivisor, hU, zero_add]

/-- Greenlees's rank-`1` divisor-effectiveness correspondence: for `U : ℤ →₀ ℤ` with `U 0 = 0`,
`rankOneDivisor U` is effective if and only if every `C_n`-fixed-point dimension is nonnegative. -/
theorem rankOneDivisor_effective_iff {U : ℤ →₀ ℤ} (hU : U 0 = 0) :
    (∀ n : ℕ+, 0 ≤ rankOneDivisor U n) ↔ (∀ n : ℕ+, 0 ≤ rankOneFixedDim U n) := by
  simp [rankOneDivisor_apply U hU]

/-- The finite cyclic subgroup `C_n ≤ UnitAddTorus (Fin 1)` of order `n : ℕ+`, obtained by pulling
back `cyclicSubgroup n` along evaluation at `0 : Fin 1`. -/
def rankOneTorusCyclicSubgroup (n : ℕ+) : AddSubgroup (UnitAddTorus (Fin 1)) :=
  (cyclicSubgroup n).comap
    { toFun := fun g ↦ g 0
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }

@[simp, grind =] theorem mem_rankOneTorusCyclicSubgroup_iff (n : ℕ+) (g : UnitAddTorus (Fin 1)) :
    g ∈ rankOneTorusCyclicSubgroup n ↔ g 0 ∈ cyclicSubgroup n := Iff.rfl

/-- A character `α : Fin 1 → ℤ` vanishes on `rankOneTorusCyclicSubgroup n` if and only if
`(n : ℤ) ∣ α 0`. -/
theorem rankOneTorusCyclicSubgroup_le_torusCharKer_iff (n : ℕ+) (α : Fin 1 → ℤ) :
    rankOneTorusCyclicSubgroup n ≤ torusCharKer α ↔ (n : ℤ) ∣ α 0 := by
  refine ⟨fun hle ↦ ?_, fun ⟨k, hk⟩ g hg ↦ ?_⟩
  · let g : UnitAddTorus (Fin 1) := fun _ ↦ (((1 : ℝ) / (n : ℝ)) : UnitAddCircle)
    have hg : g ∈ rankOneTorusCyclicSubgroup n := inv_natCast_mem_cyclicSubgroup n
    have hker : ∑ i : Fin 1, α i • g i = 0 := hle hg
    rw [Fin.sum_univ_one] at hker
    have hnat : (α 0).natAbs • g 0 = 0 := by
      rcases Int.natAbs_eq (α 0) with h | h
      · have := hker; rw [h, natCast_zsmul] at this; exact this
      · have := neg_eq_zero.mpr hker
        rw [h, neg_zsmul, neg_neg, natCast_zsmul] at this; exact this
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, addOrderOf_inv_natCast] at hnat
    exact Int.natCast_dvd.mpr hnat
  · rw [mem_torusCharKer_iff, Fin.sum_univ_one, hk, mul_comm, mul_zsmul,
      (mem_cyclicSubgroup_iff n (g 0)).mp hg, smul_zero]

/-- Canonical embedding `ℤ ↪ (Fin 1 → ℤ)` identifying rank-`1` weights with characters of
`UnitAddTorus (Fin 1)`. -/
def rankOneCharEmbedding : ℤ ↪ (Fin 1 → ℤ) where
  toFun m _ := m
  inj' _ _ h := congr_fun h 0

@[simp, grind =] theorem rankOneCharEmbedding_apply (m : ℤ) (i : Fin 1) :
    rankOneCharEmbedding m i = m := rfl

/-- Subgroup fixed-point dimension on `UnitAddTorus (Fin 1)` at `rankOneTorusCyclicSubgroup n`
coincides with `rankOneFixedDim` under `rankOneCharEmbedding`. -/
theorem complexFixedDimSubgroup_rankOneTorusCyclicSubgroup (U : ℤ →₀ ℤ) (n : ℕ+) :
    TorusVirtualRep.complexFixedDimSubgroup (U.embDomain rankOneCharEmbedding)
      (rankOneTorusCyclicSubgroup n) = rankOneFixedDim U n := by
  classical
  simp only [TorusVirtualRep.complexFixedDimSubgroup, rankOneFixedDim]
  rw [Finsupp.sum_embDomain]
  refine Finsupp.sum_congr fun m _ ↦ ?_
  by_cases hdvd : (n : ℤ) ∣ m
  · have hle : rankOneTorusCyclicSubgroup n ≤ torusCharKer (rankOneCharEmbedding m) :=
      (rankOneTorusCyclicSubgroup_le_torusCharKer_iff n _).mpr hdvd
    rw [ite_eq_left hle, ite_eq_left hdvd]
  · have hnle : ¬ rankOneTorusCyclicSubgroup n ≤ torusCharKer (rankOneCharEmbedding m) :=
      mt (rankOneTorusCyclicSubgroup_le_torusCharKer_iff n _).mp hdvd
    rw [ite_eq_right hnle, ite_eq_right hdvd]

end RankOneCyclic

/-! ### 5. Non-Vacuity and Non-Tautology Witnesses -/

section Witnesses

/-- Positive witness for `IsCotoralOne`: in rank `2`, the line `ℚ · (1, 0)` is a cotoral-one step
above `⊥`. -/
theorem exists_isCotoralOne_fin2 :
    ∃ W_H W_K : Submodule ℚ (Fin 2 → ℚ), IsCotoralOne W_H W_K := by
  let v : Fin 2 → ℚ := ![1, 0]
  have hv : v ≠ 0 := fun h ↦ by simpa [v] using congr_fun h 0
  refine ⟨⊥, Submodule.span ℚ {v}, bot_le, ?_⟩
  rw [torusCodim_bot, zero_add, torusCodim_def, finrank_span_singleton hv]

/-- Negative witness for `IsCotoralOne`: in rank `2`, `⊥ ≤ ⊤` has codimension jump `2 ≠ 1`. -/
theorem not_isCotoralOne_bot_top_fin2 :
    ¬ IsCotoralOne (⊥ : Submodule ℚ (Fin 2 → ℚ)) ⊤ := by
  rw [isCotoralOne_iff, torusCodim_top, torusCodim_bot]; omega

/-- Positive witness for `IsActual` and `IsEffectiveDim` in rank `2`. -/
theorem exists_isActual_fin2 :
    ∃ U : TorusVirtualRep 2, U ≠ 0 ∧ U.IsActual ∧ U.IsEffectiveDim := by
  let U : TorusVirtualRep 2 := Finsupp.single ![1, 0] 1
  have hact : U.IsActual := (TorusVirtualRep.isActual_single_iff ![1, 0] 1).mpr (by decide)
  refine ⟨U, fun h ↦ ?_, hact, hact.isEffectiveDim⟩
  simpa [U] using congr_arg (fun f : TorusVirtualRep 2 ↦ f ![1, 0]) h

/-- Non-tautology witness: in rank `2`, there is a virtual representation that is not actual yet
still has effective fixed-point dimensions (`IsEffectiveDim` is strictly weaker than `IsActual`). -/
theorem exists_isEffectiveDim_not_isActual_fin2 :
    ∃ U : TorusVirtualRep 2, U.IsEffectiveDim ∧ ¬ U.IsActual := by
  let α : Fin 2 → ℤ := ![1, 0]
  have hα0 : α ≠ 0 := fun h ↦ by simpa [α] using congr_fun h 0
  let U : TorusVirtualRep 2 := Finsupp.single 0 1 - Finsupp.single α 1
  refine ⟨U, fun W ↦ ?_, fun hact ↦ ?_⟩
  · rw [TorusVirtualRep.complexFixedDim_sub]
    have h0W : (fun i : Fin 2 ↦ ((0 : Fin 2 → ℤ) i : ℚ)) ∈ W := by convert W.zero_mem
    rw [TorusVirtualRep.complexFixedDim_single_of_mem h0W]
    by_cases hαW : (fun i ↦ (α i : ℚ)) ∈ W
    · rw [TorusVirtualRep.complexFixedDim_single_of_mem hαW]; omega
    · rw [TorusVirtualRep.complexFixedDim_single_of_notMem hαW]; omega
  · have hneg : 0 ≤ U α := hact α
    have hzero : (Finsupp.single (0 : Fin 2 → ℤ) (1 : ℤ)) α = 0 :=
      Finsupp.single_eq_of_ne hα0
    simp [U, hzero] at hneg

/-- Negative witness for `IsEffectiveDim` in rank `2`. -/
theorem exists_not_isEffectiveDim_fin2 :
    ∃ U : TorusVirtualRep 2, ¬ U.IsEffectiveDim := by
  refine ⟨Finsupp.single ![1, 0] (-1), fun h ↦ ?_⟩
  have htop := h ⊤
  rw [TorusVirtualRep.complexFixedDim_single_of_mem (Submodule.mem_top)] at htop
  omega

/-- Separation witness between connected-subgroup effectiveness (`IsEffectiveDim`) and all-subgroup
effectiveness (`IsEffectiveSubgroupDim`): in rank `1`, `z - z^2` has nonnegative fixed-point
dimension `0` at both connected subgroups `S^1` and `{1}`, yet has negative fixed-point dimension
`-1` at the finite cyclic subgroup `C_2`. -/
theorem exists_isEffectiveDim_not_isEffectiveSubgroupDim_fin1 :
    ∃ U : TorusVirtualRep 1, U.IsEffectiveDim ∧ ¬ U.IsEffectiveSubgroupDim := by
  let U : TorusVirtualRep 1 := Finsupp.single ![1] 1 - Finsupp.single ![2] 1
  refine ⟨U, fun W ↦ ?_, fun hsub ↦ ?_⟩
  · rw [TorusVirtualRep.complexFixedDim_sub]
    by_cases hW : W = ⊥
    · subst hW
      have h1 : (fun i : Fin 1 ↦ ((![1] : Fin 1 → ℤ) i : ℚ)) ∉ (⊥ : Submodule ℚ (Fin 1 → ℚ)) := by
        intro hm; rw [Submodule.mem_bot] at hm; simpa using congr_fun hm 0
      have h2 : (fun i : Fin 1 ↦ ((![2] : Fin 1 → ℤ) i : ℚ)) ∉ (⊥ : Submodule ℚ (Fin 1 → ℚ)) := by
        intro hm; rw [Submodule.mem_bot] at hm; simpa using congr_fun hm 0
      rw [TorusVirtualRep.complexFixedDim_single_of_notMem h1,
        TorusVirtualRep.complexFixedDim_single_of_notMem h2]
      omega
    · have htop : W = ⊤ := by
        obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
        apply Submodule.eq_top_of_finrank_eq
        have hle : Module.finrank ℚ W ≤ 1 := torusCodim_le W
        have hge : 1 ≤ Module.finrank ℚ W := by
          have h1 : Module.finrank ℚ (Submodule.span ℚ {v}) = 1 := finrank_span_singleton hv0
          have hm : Module.finrank ℚ (Submodule.span ℚ {v}) ≤ Module.finrank ℚ W :=
            Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvW))
          omega
        rw [Module.finrank_fin_fun]
        omega
      subst htop
      rw [TorusVirtualRep.complexFixedDim_single_of_mem Submodule.mem_top,
        TorusVirtualRep.complexFixedDim_single_of_mem Submodule.mem_top]
      omega
  · let two : ℕ+ := ⟨2, by decide⟩
    have h2 := hsub (rankOneTorusCyclicSubgroup two)
    rw [TorusVirtualRep.complexFixedDimSubgroup_sub] at h2
    have hnle1 : ¬ rankOneTorusCyclicSubgroup two ≤ torusCharKer ![1] := by
      rw [rankOneTorusCyclicSubgroup_le_torusCharKer_iff]; decide
    have hle2 : rankOneTorusCyclicSubgroup two ≤ torusCharKer ![2] := by
      rw [rankOneTorusCyclicSubgroup_le_torusCharKer_iff]; decide
    rw [TorusVirtualRep.complexFixedDimSubgroup_single_of_not_le hnle1,
      TorusVirtualRep.complexFixedDimSubgroup_single_of_le hle2] at h2
    omega

/-- Positive and negative membership witnesses for `eulerSubmonoid` in rank `2`. -/
theorem exists_eulerSubmonoid_mem_and_notMem_fin2 :
    ∃ (W : Submodule ℚ (Fin 2 → ℚ)) (α β : Fin 2 → ℤ),
      charEulerClass α ∈ eulerSubmonoid W ∧ charEulerClass β ∉ eulerSubmonoid W := by
  let W : Submodule ℚ (Fin 2 → ℚ) := Submodule.span ℚ {![1, 0]}
  refine ⟨W, ![0, 1], ![1, 0], ?_, ?_⟩
  · rw [charEulerClass_mem_eulerSubmonoid_iff]
    intro hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    simpa using congr_fun hc 1
  · rw [charEulerClass_mem_eulerSubmonoid_iff, not_not]
    have heq : (fun i : Fin 2 ↦ ((![1, 0] : Fin 2 → ℤ) i : ℚ)) = ![(1 : ℚ), 0] := by
      ext i; fin_cases i <;> rfl
    rw [heq]; exact Submodule.subset_span (Set.mem_singleton _)

/-- Positive witness for an effective (non-actual) rank-`1` divisor: `[|6] - [|2]` has `U 0 = 0`,
`U 2 = -1 < 0`, yet `0 ≤ rankOneDivisor U n` for every `n : ℕ+`. -/
theorem exists_effective_rankOneDivisor_virtual :
    ∃ U : ℤ →₀ ℤ, U 0 = 0 ∧ U 2 < 0 ∧ ∀ n : ℕ+, 0 ≤ rankOneDivisor U n := by
  let U : ℤ →₀ ℤ := Finsupp.single 6 1 - Finsupp.single 2 1
  have hU0 : U 0 = 0 := by simp [U]
  refine ⟨U, hU0, by simp [U], fun n ↦ ?_⟩
  rw [rankOneDivisor_apply U hU0, rankOneFixedDim_sub, rankOneFixedDim_single,
    rankOneFixedDim_single]
  by_cases h2 : (n : ℤ) ∣ 2
  · have h6 : (n : ℤ) ∣ 6 := dvd_trans h2 (by decide)
    simp [h2, h6]
  · by_cases h6 : (n : ℤ) ∣ 6 <;> simp [h2, h6]

/-- Negative witness for rank-`1` divisor effectiveness: `[|2] - [|6]` has `U 0 = 0` and takes
value `-1` at `n = 6`. -/
theorem exists_not_effective_rankOneDivisor :
    ∃ U : ℤ →₀ ℤ, U 0 = 0 ∧ ¬ ∀ n : ℕ+, 0 ≤ rankOneDivisor U n := by
  let U : ℤ →₀ ℤ := Finsupp.single 2 1 - Finsupp.single 6 1
  have hU0 : U 0 = 0 := by simp [U]
  refine ⟨U, hU0, fun h ↦ ?_⟩
  let six : ℕ+ := ⟨6, by decide⟩
  have h6 : 0 ≤ rankOneDivisor U six := h six
  rw [rankOneDivisor_apply U hU0 six, rankOneFixedDim_sub, rankOneFixedDim_single,
    rankOneFixedDim_single] at h6
  norm_num [six] at h6

end Witnesses

end AlgebraicTopology
