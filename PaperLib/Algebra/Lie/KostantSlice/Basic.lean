module

public import TauCeti.Algebra.Lie.Basis.Borel
public import TauCeti.Algebra.Lie.Basis.Cartan
public import TauCeti.Algebra.Lie.Sl2.EigenspaceMap
public import TauCeti.Algebra.Lie.Sl2.SlodowySlice.Basic
public import TauCeti.LinearAlgebra.RootSystem.CoweightLattice.Basis

import Mathlib.Algebra.DirectSum.Module
import TauCeti.Algebra.Lie.Weights.Eigenvector
import TauCeti.LinearAlgebra.Dimension.DirectSum

/-!
# Principal `sl₂`-Triples and Canonical Homogeneous Kostant Slices

Let `K` be a field of characteristic zero, `L` a finite-dimensional Lie algebra over `K` with
nondegenerate Killing form, `H` a splitting Cartan subalgebra, and `b : LieAlgebra.Basis ι H` a
Chevalley--Serre basis indexed by a finite type `ι`. This module develops:

1. **The principal coroot and principal `sl₂`-triple**: `b.principalCoroot` (`ρ^∨ = ∑ ϖᵢ^∨`),
   principal coefficients `b.principalCoeff`, and the principal `sl₂`-triple
   `(b.principalH, b.principalE, b.principalF)` with `b.isSl2Triple_principal`.
2. **The principal `ℤ`-grading by root height**: `b.principalGrade m = (ad ρ^∨).eigenspace m`,
   internal direct sum decomposition `L = ⨁_m L_m`, identifications `L_0 = H`,
   `L_1 = span (range b.e)`, `L_{-1} = span (range b.f)`, `b.posNilradical = ⨁_{m ≥ 1} L_m`, and
   `∑_{m=1}^M dim L_m = |Φ⁺|`.
3. **The canonical homogeneous Kostant slice**: `b.kostantSliceDir = ker (ad E_pr)` and
   `b.kostantSlice = F_pr + 𝔰`, the graded direct sum `L_m = [F_pr, L_{m+1}] ⊕ (𝔰 ∩ L_m)`,
   injectivity of `ad F_pr` on `n⁺` and isomorphism `L_1 ≃ H`, `𝔰 ⊆ n⁺`, `dim 𝔰 = |ι|`, and a
   homogeneous basis `b.kostantSliceBasis` with positive integer exponents `b.kostantExponent`
   satisfying `∑ a, b.kostantExponent a = |Φ⁺|`.
-/

public section

open LieAlgebra LieModule Module TauCeti

namespace LieAlgebra.Basis

universe u v w

variable {K : Type u} {L : Type v} {ι : Type w}
  [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L}

/-! ### Section 1: Principal coroot and principal `sl₂`-triple -/

section PrincipalSl2

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] in
/-- When `ι` is empty, `L` is trivial (`Subsingleton L`). -/
theorem subsingleton_of_isEmpty [Finite ι] (b : LieAlgebra.Basis ι H) [IsEmpty ι] :
    Subsingleton L := by
  have htop : (⊤ : LieSubalgebra K L) = ⊥ := by
    rw [← b.span_ef, Set.range_eq_empty, Set.range_eq_empty, Set.union_empty]
    exact eq_bot_iff.mpr (LieSubalgebra.lieSpan_le.mpr (by simp))
  refine ⟨fun x y ↦ ?_⟩
  have hx : x ∈ (⊥ : LieSubalgebra K L) := htop ▸ LieSubalgebra.mem_top x
  have hy : y ∈ (⊥ : LieSubalgebra K L) := htop ▸ LieSubalgebra.mem_top y
  rw [(LieSubalgebra.mem_bot x).mp hx, (LieSubalgebra.mem_bot y).mp hy]

omit [IsKilling K L] in
/-- The raising generators `b.e` are linearly independent over `K`. -/
theorem linearIndependent_e [Finite ι] (b : LieAlgebra.Basis ι H) :
    LinearIndependent K b.e := by
  let := Fintype.ofFinite ι
  let := b.isCartanSubalgebra
  let := b.isTriangularizable
  have hinj : Function.Injective (fun i : ι ↦ ⇑(b.baseSupp i)) := fun i j hij ↦
    b.linearIndependent_baseSupp.injective <| LinearMap.coe_injective hij
  have hind : iSupIndep fun i : ι ↦ (rootSpace H ⇑(b.baseSupp i) : Submodule K L) :=
    (LieSubmodule.iSupIndep_toSubmodule.mpr (LieModule.iSupIndep_genWeightSpace K H L)).comp hinj
  exact iSupIndep.linearIndependent _ hind (fun i ↦ TauCeti.lieBasis_e_mem_rootSpace b i)
    (fun i ↦ (b.sl2 i).e_ne_zero)

omit [IsKilling K L] in
/-- The lowering generators `b.f` are linearly independent over `K`. -/
theorem linearIndependent_f [Finite ι] (b : LieAlgebra.Basis ι H) :
    LinearIndependent K b.f := by
  let := Fintype.ofFinite ι
  let := b.isCartanSubalgebra
  let := b.isTriangularizable
  have hinj : Function.Injective (fun i : ι ↦ -⇑(b.baseSupp i)) := fun i j hij ↦
    b.linearIndependent_baseSupp.injective <| LinearMap.coe_injective (neg_inj.mp hij)
  have hind : iSupIndep fun i : ι ↦ (rootSpace H (-⇑(b.baseSupp i)) : Submodule K L) :=
    (LieSubmodule.iSupIndep_toSubmodule.mpr (LieModule.iSupIndep_genWeightSpace K H L)).comp hinj
  exact iSupIndep.linearIndependent _ hind (fun i ↦ TauCeti.lieBasis_f_mem_rootSpace b i)
    (fun i ↦ (b.sl2 i).f_ne_zero)

variable [Fintype ι] (b : LieAlgebra.Basis ι H)

/-- The positive nilradical `n⁺` associated to a Chevalley--Serre basis `b`. -/
noncomputable def posNilradical : LieSubalgebra K L :=
  let := b.isCartanSubalgebra
  let := b.isTriangularizable
  TauCeti.positiveNilradical H b.base

/-- Number of positive roots `|Φ⁺|` of the based root system attached to `b`. -/
noncomputable def cardPosRoots : ℕ :=
  let := b.isCartanSubalgebra
  let := b.isTriangularizable
  (TauCeti.posRootsFinset (IsKilling.rootSystem H) b.base).card

/-- `b.posNilradical` is the Lie span of `Set.range b.e`. -/
theorem posNilradical_eq_lieSpan_e :
    b.posNilradical = LieSubalgebra.lieSpan K L (Set.range b.e) := by
  let := b.isCartanSubalgebra
  let := b.isTriangularizable
  simpa [posNilradical] using b.positiveNilradical_eq_lieSpan_e

/-- `b.posNilradical` agrees with `TauCeti.positiveNilradical H b.base`. -/
theorem posNilradical_eq :
    b.posNilradical =
      let := b.isCartanSubalgebra
      let := b.isTriangularizable
      TauCeti.positiveNilradical H b.base := by
  rw [posNilradical]

/-- When `[H.IsCartanSubalgebra]` and `[IsTriangularizable K H L]` are in scope, `b.cardPosRoots`
agrees with `(TauCeti.posRootsFinset (IsKilling.rootSystem H) b.base).card`. -/
theorem cardPosRoots_eq [H.IsCartanSubalgebra] [IsTriangularizable K H L] :
    b.cardPosRoots = (TauCeti.posRootsFinset (IsKilling.rootSystem H) b.base).card := by
  rw [cardPosRoots]

/-- The **principal coroot** (Weyl covector) `ρ^∨ = ∑_{i} ϖᵢ^∨ ∈ H` attached to a Chevalley--Serre
basis `b`, characterized by `αᵢ(ρ^∨) = 1` for every simple root `αᵢ`. -/
noncomputable def principalCoroot : H :=
  let := b.isCartanSubalgebra
  let := b.isTriangularizable
  ∑ j : b.base.support, b.base.fundamentalCoweightBasis j

/-- Definitional expansion of `principalCoroot` as the sum of fundamental coweights. -/
theorem principalCoroot_def :
    b.principalCoroot =
      let := b.isCartanSubalgebra
      let := b.isTriangularizable
      ∑ j : b.base.support, b.base.fundamentalCoweightBasis j := by
  rw [principalCoroot]

/-- Every simple root evaluates to `1` on the principal coroot `ρ^∨`. -/
@[simp]
theorem baseSupp_principalCoroot (i : ι) : b.baseSupp i b.principalCoroot = 1 := by
  let := b.isCartanSubalgebra
  let := b.isTriangularizable
  classical
  have h1 : (IsKilling.rootSystem H).root' (b.baseSupportEquiv i) b.principalCoroot = 1 := by
    rw [principalCoroot_def, map_sum]
    simp only [RootPairing.Base.root'_fundamentalCoweightBasis, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte]
  simpa only [RootPairing.root', IsKilling.rootSystem_toLinearMap_apply,
    IsKilling.rootSystem_root_apply, coe_baseSupportEquiv_apply] using h1

/-- The **principal coefficients** `cᵢ ∈ K` expanding `ρ^∨ = ∑ᵢ cᵢ hᵢ` in the basis of simple
coroots. -/
noncomputable def principalCoeff (i : ι) : K :=
  b.cartanBasis.repr b.principalCoroot i

/-- Definitional formula for `principalCoeff`. -/
theorem principalCoeff_def (i : ι) :
    b.principalCoeff i = b.cartanBasis.repr b.principalCoroot i := by
  rw [principalCoeff]

/-- Expansion of `principalCoroot` in the simple-coroot basis `b.h'`. -/
theorem sum_principalCoeff_smul_h' :
    ∑ i : ι, b.principalCoeff i • b.h' i = b.principalCoroot := by
  simpa only [principalCoeff_def, b.cartanBasis_apply] using
    b.cartanBasis.sum_repr b.principalCoroot

/-- Expansion of `principalCoroot` inside `L` in terms of `b.h`. -/
theorem sum_principalCoeff_smul_h :
    ∑ i : ι, b.principalCoeff i • b.h i = (b.principalCoroot : L) := by
  have h := congrArg H.incl b.sum_principalCoeff_smul_h'
  have hh' : ∀ i : ι, (b.h' i : L) = b.h i := fun _ ↦ rfl
  simpa only [map_sum, map_smul, LieSubalgebra.coe_incl, hh'] using h

/-- The principal coefficients satisfy the linear system `∑ⱼ A_{ij} cⱼ = 1`. -/
theorem sum_A_mul_principalCoeff (i : ι) :
    ∑ j : ι, (b.A i j : K) * b.principalCoeff j = 1 := by
  have h := congrArg (b.baseSupp i) b.sum_principalCoeff_smul_h'
  rw [b.baseSupp_principalCoroot, map_sum] at h
  simpa [map_smul, mul_comm] using h

/-- The neutral element `H_pr = 2 ρ^∨` of the principal `sl₂`-triple. -/
noncomputable def principalH : L :=
  (2 : K) • (b.principalCoroot : L)

/-- The raising element `E_pr = ∑ᵢ (2 cᵢ) eᵢ` of the principal `sl₂`-triple. -/
noncomputable def principalE : L :=
  ∑ i : ι, (2 * b.principalCoeff i) • b.e i

/-- The lowering element `F_pr = ∑ᵢ fᵢ` of the principal `sl₂`-triple. -/
noncomputable def principalF : L :=
  ∑ i : ι, b.f i

theorem principalH_def : b.principalH = (2 : K) • (b.principalCoroot : L) := by rw [principalH]

theorem principalE_def : b.principalE = ∑ i : ι, (2 * b.principalCoeff i) • b.e i := by
  rw [principalE]

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] in
theorem principalF_def : b.principalF = ∑ i : ι, b.f i := by rw [principalF]

/-- `[ρ^∨, eᵢ] = eᵢ` for every simple raising generator `eᵢ`. -/
@[simp]
theorem lie_principalCoroot_e (i : ι) : ⁅(b.principalCoroot : L), b.e i⁆ = b.e i := by
  have h := b.baseSupp_apply_smul_e i b.principalCoroot
  rw [b.baseSupp_principalCoroot, one_smul] at h
  exact h.symm

/-- `[ρ^∨, fᵢ] = -fᵢ` for every simple lowering generator `fᵢ`. -/
@[simp]
theorem lie_principalCoroot_f (i : ι) : ⁅(b.principalCoroot : L), b.f i⁆ = -b.f i := by
  have h := b.baseSupp_apply_smul_f i b.principalCoroot
  rw [b.baseSupp_principalCoroot, one_smul] at h
  exact neg_eq_iff_eq_neg.mp h.symm

/-- `[ρ^∨, x] = 0` for every Cartan element `x ∈ H`. -/
theorem lie_principalCoroot_of_mem_cartan {x : L} (hx : x ∈ H) :
    ⁅(b.principalCoroot : L), x⁆ = 0 := by
  let := b.isLieAbelian_cartan
  exact LieSubalgebra.lie_eq_zero_of_mem b.principalCoroot.2 hx

/-- `[E_pr, F_pr] = H_pr`. -/
@[simp]
theorem lie_principalE_principalF : ⁅b.principalE, b.principalF⁆ = b.principalH := by
  classical
  rw [principalE_def, principalF_def, principalH_def, ← b.sum_principalCoeff_smul_h,
    Finset.smul_sum, sum_lie]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lie_sum, Finset.sum_eq_single i]
  · rw [smul_lie, (b.sl2 i).lie_e_f, mul_smul]
  · intro j _ hji
    rw [smul_lie, b.lie_e_f_ne i j hji.symm, smul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- `[H_pr, E_pr] = 2 • E_pr`. -/
@[simp]
theorem lie_principalH_principalE : ⁅b.principalH, b.principalE⁆ = 2 • b.principalE := by
  rw [principalH_def, principalE_def, smul_lie, lie_sum, ← Nat.cast_smul_eq_nsmul K 2,
    Nat.cast_ofNat]
  have hsum : ∑ i : ι, ⁅(b.principalCoroot : L), (2 * b.principalCoeff i) • b.e i⁆ =
      ∑ i : ι, (2 * b.principalCoeff i) • b.e i :=
    Finset.sum_congr rfl fun i _ ↦ by rw [lie_smul, b.lie_principalCoroot_e]
  rw [hsum]

/-- `[H_pr, F_pr] = -(2 • F_pr)`. -/
@[simp]
theorem lie_principalH_principalF : ⁅b.principalH, b.principalF⁆ = -(2 • b.principalF) := by
  rw [principalH_def, principalF_def, smul_lie, lie_sum, ← Nat.cast_smul_eq_nsmul K 2,
    Nat.cast_ofNat, ← smul_neg, ← Finset.sum_neg_distrib]
  have hsum : ∑ i : ι, ⁅(b.principalCoroot : L), b.f i⁆ = ∑ i : ι, -b.f i :=
    Finset.sum_congr rfl fun i _ ↦ b.lie_principalCoroot_f i
  rw [hsum]

/-- `[ρ^∨, E_pr] = E_pr`. -/
@[simp]
theorem lie_principalCoroot_principalE :
    ⁅(b.principalCoroot : L), b.principalE⁆ = b.principalE := by
  rw [principalE_def, lie_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [lie_smul, b.lie_principalCoroot_e]

/-- `[ρ^∨, F_pr] = -F_pr`. -/
@[simp]
theorem lie_principalCoroot_principalF :
    ⁅(b.principalCoroot : L), b.principalF⁆ = -b.principalF := by
  rw [principalF_def, lie_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ b.lie_principalCoroot_f i

/-- When `ι` is nonempty, `principalH ≠ 0`. -/
theorem principalH_ne_zero [Nonempty ι] : b.principalH ≠ 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  intro h0
  have h1 : ⁅b.principalH, b.e i⁆ = (2 : K) • b.e i := by
    rw [principalH_def, smul_lie, b.lie_principalCoroot_e]
  rw [h0, zero_lie] at h1
  exact (b.sl2 i).e_ne_zero ((smul_eq_zero.mp h1.symm).resolve_left two_ne_zero)

/-- **The principal `sl₂`-triple**: for nonempty `ι`, `(H_pr, E_pr, F_pr)` is an `sl₂`-triple in
`L`. -/
theorem isSl2Triple_principal [Nonempty ι] :
    IsSl2Triple b.principalH b.principalE b.principalF where
  h_ne_zero := b.principalH_ne_zero
  lie_e_f := b.lie_principalE_principalF
  lie_h_e_nsmul := b.lie_principalH_principalE
  lie_h_f_nsmul := b.lie_principalH_principalF

end PrincipalSl2

/-! ### Section 2: Principal `ℤ`-grading by root height -/

section PrincipalGrading

variable [Fintype ι] (b : LieAlgebra.Basis ι H)

/-- The degree-`m` piece `L_m = {x ∈ L | [ρ^∨, x] = m • x}` of the principal `ℤ`-grading. -/
noncomputable def principalGrade (m : ℤ) : Submodule K L :=
  (ad K L (b.principalCoroot : L)).eigenspace (m : K)

theorem principalGrade_def (m : ℤ) :
    b.principalGrade m = (ad K L (b.principalCoroot : L)).eigenspace (m : K) := by
  rw [principalGrade]

@[simp]
theorem mem_principalGrade {m : ℤ} {x : L} :
    x ∈ b.principalGrade m ↔ ⁅(b.principalCoroot : L), x⁆ = (m : K) • x := by
  simp [principalGrade]

/-- The degree-`m` piece coincides with the `(2m)`-eigenspace of `ad H_pr`. -/
theorem principalGrade_eq_eigenspace_principalH (m : ℤ) :
    b.principalGrade m = (ad K L b.principalH).eigenspace ((2 * m : ℤ) : K) := by
  ext x
  simp only [mem_principalGrade, Module.End.mem_eigenspace_iff, ad_apply, Int.cast_mul,
    Int.cast_ofNat, mul_smul]
  refine ⟨fun h ↦ by rw [principalH_def, smul_lie, h], fun h ↦ ?_⟩
  rw [principalH_def, smul_lie] at h
  have h2 : (2 : K) • (⁅(b.principalCoroot : L), x⁆ - (m : K) • x) = 0 := by
    rw [smul_sub, h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- The bracket is compatible with the principal `ℤ`-grading: `[L_m, L_n] ⊆ L_{m + n}`. -/
theorem lie_mem_principalGrade {m n : ℤ} {x y : L}
    (hx : x ∈ b.principalGrade m) (hy : y ∈ b.principalGrade n) :
    ⁅x, y⁆ ∈ b.principalGrade (m + n) := by
  rw [mem_principalGrade] at hx hy ⊢
  rw [leibniz_lie, hx, hy, smul_lie, lie_smul, Int.cast_add, add_smul]

/-- Every root `α` evaluates on `ρ^∨` to its integer height `b.base.height α`. -/
theorem root_apply_principalCoroot_eq_height [H.IsCartanSubalgebra] [IsTriangularizable K H L]
    (α : H.root) :
    (α : Weight K H L) b.principalCoroot = (b.base.height α : K) := by
  let g : Dual K H →+ K := (Dual.eval K H b.principalCoroot).toAddMonoidHom
  have hg : ∀ j ∈ b.base.support, g ((IsKilling.rootSystem H).root j) = (1 : K) := by
    intro j hj
    let i := b.baseSupportEquiv.symm ⟨j, hj⟩
    have hi : (b.baseSupportEquiv i : H.root) = j :=
      congrArg Subtype.val (b.baseSupportEquiv.apply_symm_apply ⟨j, hj⟩)
    rw [← hi]
    simp [g, IsKilling.rootSystem_root_apply, coe_baseSupportEquiv_apply]
  simpa [g, IsKilling.rootSystem_root_apply] using
    TauCeti.apply_root_eq_height_zsmul (IsKilling.rootSystem H) b.base g hg α

private theorem height_neg_root [H.IsCartanSubalgebra] [IsTriangularizable K H L] (α : H.root) :
    b.base.height (-α) = -b.base.height α := by
  have h : ((-α : H.root) : Weight K H L) b.principalCoroot =
      -((α : Weight K H L) b.principalCoroot) := by
    change (-((α : Weight K H L) : H → K)) b.principalCoroot = _
    simp
  rw [b.root_apply_principalCoroot_eq_height, b.root_apply_principalCoroot_eq_height] at h
  exact Int.cast_injective (by simpa using h)

/-- Every root space `L_α` lies in `principalGrade b (b.base.height α)`. -/
theorem rootSpace_le_principalGrade [H.IsCartanSubalgebra] [IsTriangularizable K H L] (α : H.root) :
    (rootSpace H (α : H → K) : Submodule K L) ≤ b.principalGrade (b.base.height α) := by
  intro x hx
  rw [mem_principalGrade, ← LieSubalgebra.coe_bracket_of_module,
    IsKilling.lie_eq_smul_of_mem_rootSpace hx b.principalCoroot]
  exact congrArg (· • x) (b.root_apply_principalCoroot_eq_height α)

omit [IsKilling K L] [Fintype ι] in
private theorem le_of_forall_root_of_cartan [H.IsCartanSubalgebra] [IsTriangularizable K H L]
    {S : Submodule K L} (h0 : (H : Submodule K L) ≤ S)
    (hroot : ∀ α : H.root, (rootSpace H (α : H → K) : Submodule K L) ≤ S) :
    ⊤ ≤ S := by
  have htop : ⨆ χ : Weight K H L, (genWeightSpace L (χ : H → K) : Submodule K L) = ⊤ := by
    rw [← LieSubmodule.iSup_toSubmodule, LieModule.iSup_genWeightSpace_eq_top' K H L]; rfl
  rw [← htop]
  refine iSup_le fun χ ↦ ?_
  by_cases hχ : χ.IsNonZero
  · exact hroot ⟨χ, by simpa [LieSubalgebra.root] using hχ⟩
  · rw [not_not] at hχ
    have hχ0 : (χ : H → K) = 0 := by rw [hχ.eq]
    rw [hχ0]
    exact (congrArg LieSubmodule.toSubmodule (LieAlgebra.rootSpace_zero_eq K L H)).le.trans h0

/-- The Cartan subalgebra lies in degree `0`. -/
theorem cartan_le_principalGrade_zero : (H : Submodule K L) ≤ b.principalGrade 0 := by
  intro x hx
  rw [mem_principalGrade, Int.cast_zero, zero_smul]
  exact b.lie_principalCoroot_of_mem_cartan hx

/-- Each `b.e i` lies in degree `1`. -/
theorem e_mem_principalGrade_one (i : ι) : b.e i ∈ b.principalGrade 1 := by simp

/-- Each `b.f i` lies in degree `-1`. -/
theorem f_mem_principalGrade_neg_one (i : ι) : b.f i ∈ b.principalGrade (-1) := by simp

/-- `principalE` lies in degree `1`. -/
theorem principalE_mem_principalGrade_one : b.principalE ∈ b.principalGrade 1 := by simp

/-- `principalF` lies in degree `-1`. -/
theorem principalF_mem_principalGrade_neg_one : b.principalF ∈ b.principalGrade (-1) := by simp

/-- **Internal direct sum decomposition** `L = ⨁_{m : ℤ} L_m`. -/
theorem isInternal_principalGrade : DirectSum.IsInternal b.principalGrade := by
  let := b.isCartanSubalgebra
  let := b.isTriangularizable
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨(ad K L (b.principalCoroot : L)).eigenspaces_iSupIndep.comp Int.cast_injective,
    top_unique (le_of_forall_root_of_cartan
      (b.cartan_le_principalGrade_zero.trans (le_iSup b.principalGrade 0))
      fun α ↦ (b.rootSpace_le_principalGrade α).trans (le_iSup b.principalGrade _))⟩

/-- The principal grading is supported in a bounded interval `[-M, M]`. -/
theorem exists_principalGrade_eq_bot :
    ∃ M : ℕ, ∀ m : ℤ, (M : ℤ) < |m| → b.principalGrade m = ⊥ := by
  let := b.isCartanSubalgebra
  let := b.isTriangularizable
  classical
  let s : Finset ℕ := Finset.univ.image fun α : H.root ↦ (b.base.height α).natAbs
  refine ⟨s.sup id, fun m hm ↦ le_bot_iff.mp fun x hx ↦ ?_⟩
  have hle_compl : (⊤ : Submodule K L) ≤ ⨆ k ∈ ({m}ᶜ : Set ℤ), b.principalGrade k := by
    refine le_of_forall_root_of_cartan (H := H) ?_ fun α ↦ ?_
    · exact b.cartan_le_principalGrade_zero.trans
        (le_iSup₂ (f := fun k (_ : k ∈ ({m}ᶜ : Set ℤ)) ↦ b.principalGrade k) (0 : ℤ)
          (by intro heq; rw [← heq, abs_zero] at hm; omega))
    · have hle' : (b.base.height α).natAbs ≤ s.sup id :=
        Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_univ α))
      have hne : b.base.height α ≠ m := by
        intro heq; subst heq
        have : ((b.base.height α).natAbs : ℤ) = |b.base.height α| := Int.natCast_natAbs _
        omega
      exact (b.rootSpace_le_principalGrade α).trans
        (le_iSup₂ (f := fun k (_ : k ∈ ({m}ᶜ : Set ℤ)) ↦ b.principalGrade k)
          (b.base.height α) hne)
  exact Submodule.disjoint_def.mp
    (b.isInternal_principalGrade.submodule_iSupIndep.disjoint_biSup (by simp))
    x hx (hle_compl Submodule.mem_top)

/-- Every degree-`m` piece for `m ≠ 0` is the supremum of the root spaces of height `m`. -/
theorem principalGrade_eq_iSup_rootSpace [H.IsCartanSubalgebra] [IsTriangularizable K H L]
    {m : ℤ} (hm : m ≠ 0) :
    b.principalGrade m =
      ⨆ (α : H.root) (_ : b.base.height α = m), (rootSpace H (α : H → K) : Submodule K L) := by
  refine le_antisymm ?_ (iSup₂_le fun α hα ↦ hα ▸ b.rootSpace_le_principalGrade α)
  set S := ⨆ (α : H.root) (_ : b.base.height α = m), (rootSpace H (α : H → K) : Submodule K L)
  set T := ⨆ k ∈ ({m}ᶜ : Set ℤ), b.principalGrade k
  have hST : S ⊔ T = ⊤ := by
    refine top_unique (le_of_forall_root_of_cartan (H := H) ?_ fun α ↦ ?_)
    · exact (b.cartan_le_principalGrade_zero.trans
        (le_iSup₂ (f := fun k (_ : k ∈ ({m}ᶜ : Set ℤ)) ↦ b.principalGrade k)
          (0 : ℤ) hm.symm)).trans le_sup_right
    · by_cases hα : b.base.height α = m
      · exact (le_iSup₂ (f := fun (β : H.root) (_ : b.base.height β = m) ↦
          (rootSpace H (β : H → K) : Submodule K L)) α hα).trans le_sup_left
      · exact ((b.rootSpace_le_principalGrade α).trans
          (le_iSup₂ (f := fun k (_ : k ∈ ({m}ᶜ : Set ℤ)) ↦ b.principalGrade k)
            (b.base.height α) hα)).trans le_sup_right
  have hSle : S ≤ b.principalGrade m := iSup₂_le fun α hα ↦ hα ▸ b.rootSpace_le_principalGrade α
  have hdisj : Disjoint (b.principalGrade m) T :=
    b.isInternal_principalGrade.submodule_iSupIndep.disjoint_biSup (by simp)
  intro x hx
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp (hST.symm ▸ Submodule.mem_top : x ∈ S ⊔ T)
  have ht0 : t = 0 := Submodule.disjoint_def.mp hdisj t
    (by simpa using Submodule.sub_mem _ hx (hSle hs)) ht
  simpa [ht0] using hs

/-- `L_0 = H`: the degree-`0` piece of the principal grading is the Cartan subalgebra. -/
theorem principalGrade_zero_eq : b.principalGrade 0 = (H : Submodule K L) := by
  let := b.isCartanSubalgebra
  let := b.isTriangularizable
  refine le_antisymm ?_ b.cartan_le_principalGrade_zero
  set T := ⨆ k ∈ ({(0 : ℤ)}ᶜ : Set ℤ), b.principalGrade k
  have hHT : (H : Submodule K L) ⊔ T = ⊤ := by
    refine top_unique (le_of_forall_root_of_cartan le_sup_left fun α ↦ ?_)
    exact ((b.rootSpace_le_principalGrade α).trans
      (le_iSup₂ (f := fun k (_ : k ∈ ({(0 : ℤ)}ᶜ : Set ℤ)) ↦ b.principalGrade k)
        (b.base.height α) (b.base.height_ne_zero α))).trans le_sup_right
  have hdisj : Disjoint (b.principalGrade 0) T :=
    b.isInternal_principalGrade.submodule_iSupIndep.disjoint_biSup (by simp)
  intro x hx
  obtain ⟨h, hh, t, ht, rfl⟩ := Submodule.mem_sup.mp
    (hHT.symm ▸ Submodule.mem_top : x ∈ (H : Submodule K L) ⊔ T)
  have ht0 : t = 0 := Submodule.disjoint_def.mp hdisj t
    (by simpa using Submodule.sub_mem _ hx (b.cartan_le_principalGrade_zero hh)) ht
  simpa [ht0] using hh

/-- `L_1 = span (range b.e)`. -/
theorem principalGrade_one_eq_span_e :
    b.principalGrade 1 = Submodule.span K (Set.range b.e) := by
  let := b.isCartanSubalgebra
  let := b.isTriangularizable
  rw [b.principalGrade_eq_iSup_rootSpace one_ne_zero]
  refine le_antisymm (iSup₂_le fun α hα ↦ ?_)
    (Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun i ↦ ?_)
  · have hmem : α ∈ b.base.support := b.base.height_eq_one_iff.mp hα
    let i := b.baseSupportEquiv.symm ⟨α, hmem⟩
    have hi : (b.baseSupportEquiv i : H.root) = α :=
      congrArg Subtype.val (b.baseSupportEquiv.apply_symm_apply ⟨α, hmem⟩)
    have hmem_e : b.e i ∈ rootSpace H (α : H → K) := by
      rw [← hi]
      simpa only [coe_baseSupportEquiv_apply] using TauCeti.lieBasis_e_mem_rootSpace b i
    have hspan := LieAlgebra.IsKilling.toSubmodule_rootSpace_eq_span
      (α : Weight K H L) (H.isNonZero_coe_root α) (b.e i) (b.sl2 i).e_ne_zero hmem_e
    have hspan' : (rootSpace H (α : H → K) : Submodule K L) = K ∙ b.e i := hspan
    rw [hspan', Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨i, rfl⟩
  · have hmem : b.e i ∈
        (rootSpace H ((b.baseSupportEquiv i : H.root) : H → K) : Submodule K L) := by
      simpa only [LieSubmodule.mem_toSubmodule, coe_baseSupportEquiv_apply] using
        TauCeti.lieBasis_e_mem_rootSpace b i
    exact le_iSup₂ (f := fun (α : H.root) (_ : b.base.height α = 1) ↦
      (rootSpace H (α : H → K) : Submodule K L)) (b.baseSupportEquiv i)
      (b.base.height_one_of_mem_support (b.baseSupportEquiv i).2) hmem

/-- `L_{-1} = span (range b.f)`. -/
theorem principalGrade_neg_one_eq_span_f :
    b.principalGrade (-1) = Submodule.span K (Set.range b.f) := by
  let := b.isCartanSubalgebra
  let := b.isTriangularizable
  rw [b.principalGrade_eq_iSup_rootSpace (by norm_num)]
  refine le_antisymm (iSup₂_le fun α hα ↦ ?_)
    (Submodule.span_le.mpr <| Set.range_subset_iff.mpr fun i ↦ ?_)
  · have hneg_ht : b.base.height (-α) = 1 := by rw [b.height_neg_root α, hα]; norm_num
    have hmem : -α ∈ b.base.support := b.base.height_eq_one_iff.mp hneg_ht
    let i := b.baseSupportEquiv.symm ⟨-α, hmem⟩
    have hi : (b.baseSupportEquiv i : H.root) = -α :=
      congrArg Subtype.val (b.baseSupportEquiv.apply_symm_apply ⟨-α, hmem⟩)
    have hαeq : (α : H → K) = -⇑(b.baseSupp i) := by
      have h1 : (b.baseSupp i : H → K) = ⇑((-α : H.root) : Weight K H L) := by
        rw [← hi]; rfl
      ext z
      have h2 := congrFun h1 z
      have h3 : (b.baseSupp i) z = -((α : Weight K H L) z) := by simpa using h2
      simpa using (neg_eq_iff_eq_neg.mpr h3).symm
    have hmem_f : b.f i ∈ rootSpace H (α : H → K) := by
      change b.f i ∈ genWeightSpace L (α : H → K)
      rw [hαeq]
      exact TauCeti.lieBasis_f_mem_rootSpace b i
    have hspan := LieAlgebra.IsKilling.toSubmodule_rootSpace_eq_span
      (α : Weight K H L) (H.isNonZero_coe_root α) (b.f i) (b.sl2 i).f_ne_zero hmem_f
    have hspan' : (rootSpace H (α : H → K) : Submodule K L) = K ∙ b.f i := hspan
    rw [hspan', Submodule.span_singleton_le_iff_mem]
    exact Submodule.subset_span ⟨i, rfl⟩
  · let α : H.root := -(b.baseSupportEquiv i : H.root)
    have hht : b.base.height α = -1 := by
      rw [b.height_neg_root, b.base.height_one_of_mem_support (b.baseSupportEquiv i).2]
    have hαeq : (α : H → K) = -⇑(b.baseSupp i) := by
      ext z
      simp [α, IsKilling.val_neg_root, coe_baseSupportEquiv_apply]
    have hmem_f : b.f i ∈ (rootSpace H (α : H → K) : Submodule K L) := by
      change b.f i ∈ genWeightSpace L (α : H → K)
      rw [hαeq]
      exact TauCeti.lieBasis_f_mem_rootSpace b i
    exact le_iSup₂ (f := fun (β : H.root) (_ : b.base.height β = -1) ↦
      (rootSpace H (β : H → K) : Submodule K L)) α hht hmem_f

/-- `dim L_1 = |ι|`. -/
theorem finrank_principalGrade_one : Module.finrank K (b.principalGrade 1) = Fintype.card ι := by
  rw [b.principalGrade_one_eq_span_e, finrank_span_eq_card (linearIndependent_e b)]

/-- `dim L_{-1} = |ι|`. -/
theorem finrank_principalGrade_neg_one :
    Module.finrank K (b.principalGrade (-1)) = Fintype.card ι := by
  rw [b.principalGrade_neg_one_eq_span_f, finrank_span_eq_card (linearIndependent_f b)]

/-- The positive nilradical is the supremum (internal direct sum) of the strictly positive
principal graded pieces `L_m` (`m ≥ 1`). -/
theorem posNilradical_eq_iSup_principalGrade :
    (b.posNilradical : Submodule K L) =
      ⨆ (m : ℕ), b.principalGrade ((m + 1 : ℕ) : ℤ) := by
  let := b.isCartanSubalgebra
  let := b.isTriangularizable
  refine le_antisymm ?_ (iSup_le fun m ↦ ?_)
  · intro x hx
    change x ∈ b.posNilradical at hx
    rw [b.posNilradical_eq_lieSpan_e] at hx
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩
      exact Submodule.mem_iSup_of_mem 0 (by simp)
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul c _ _ ha => exact Submodule.smul_mem _ c ha
    | lie u v _ _ hu hv =>
      rw [Submodule.mem_iSup_iff_exists_finsupp] at hu hv
      rcases hu with ⟨fu, hfu, rfl⟩
      rcases hv with ⟨fv, hfv, rfl⟩
      simp only [Finsupp.sum, sum_lie, lie_sum]
      refine Submodule.sum_mem _ fun n _ ↦ Submodule.sum_mem _ fun m _ ↦ ?_
      have hcast : ((m + 1 : ℕ) : ℤ) + ((n + 1 : ℕ) : ℤ) =
          ((m + n + 1 + 1 : ℕ) : ℤ) := by push_cast; ring
      exact Submodule.mem_iSup_of_mem (m + n + 1)
        (hcast ▸ b.lie_mem_principalGrade (hfu m) (hfv n))
  · rw [b.principalGrade_eq_iSup_rootSpace (by positivity), b.posNilradical_eq]
    refine iSup₂_le fun α hα ↦ ?_
    have hpos : α ∈ TauCeti.posRoots (IsKilling.rootSystem H) b.base := by
      rw [TauCeti.mem_posRoots, RootPairing.Base.isPos_iff]; omega
    exact fun x hx ↦ TauCeti.mem_positiveNilradical_of_mem_rootSpace H b.base hpos hx

/-- Every degree-`m` piece for `m ≥ 1` lies in the positive nilradical. -/
theorem principalGrade_le_posNilradical {m : ℤ} (hm : 1 ≤ m) :
    b.principalGrade m ≤ (b.posNilradical : Submodule K L) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = ((k + 1 : ℕ) : ℤ) := ⟨(m - 1).toNat, by omega⟩
  rw [b.posNilradical_eq_iSup_principalGrade]
  exact le_iSup (fun n : ℕ ↦ b.principalGrade ((n + 1 : ℕ) : ℤ)) k

/-- Truncated direct-sum identity for the positive nilradical up to any upper bound `M`. -/
theorem posNilradical_eq_biSup_principalGrade {M : ℕ}
    (hM : ∀ m : ℤ, (M : ℤ) < m → b.principalGrade m = ⊥) :
    (b.posNilradical : Submodule K L) =
      ⨆ m ∈ Finset.Icc (1 : ℕ) M, b.principalGrade (m : ℤ) := by
  rw [b.posNilradical_eq_iSup_principalGrade]
  refine le_antisymm (iSup_le fun n ↦ ?_) (iSup₂_le fun m hm ↦ ?_)
  · by_cases hn : n + 1 ≤ M
    · exact le_iSup₂ (f := fun m (_ : m ∈ Finset.Icc 1 M) ↦ b.principalGrade (m : ℤ))
        (n + 1) (Finset.mem_Icc.mpr ⟨by omega, hn⟩)
    · rw [hM _ (by omega)]; exact bot_le
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 :=
      Nat.exists_eq_succ_of_ne_zero (by have := (Finset.mem_Icc.mp hm).1; omega)
    exact le_iSup (fun n : ℕ ↦ b.principalGrade ((n + 1 : ℕ) : ℤ)) k

/-- Dimension of the positive nilradical equals the number of positive roots `|Φ⁺|`. -/
theorem finrank_posNilradical :
    Module.finrank K b.posNilradical = b.cardPosRoots := by
  let := b.isCartanSubalgebra
  let := b.isTriangularizable
  classical
  rw [b.posNilradical_eq, b.cardPosRoots_eq]
  have hindep : iSupIndep fun α : TauCeti.posRootsFinset (IsKilling.rootSystem H) b.base ↦
      (rootSpace H ((α : H.root) : H → K) : Submodule K L) := by
    have hinj : Function.Injective
        (fun α : TauCeti.posRootsFinset (IsKilling.rootSystem H) b.base ↦
          (((α : H.root) : Weight K H L) : H → K)) := fun x y hxy ↦
      Subtype.ext (Subtype.ext (Weight.ext (congrFun hxy)))
    exact (LieSubmodule.iSupIndep_toSubmodule.mpr (LieModule.iSupIndep_genWeightSpace K H L)).comp
      hinj
  have hsup : (TauCeti.positiveNilradical H b.base : Submodule K L) =
      ⨆ α : TauCeti.posRootsFinset (IsKilling.rootSystem H) b.base,
        (rootSpace H ((α : H.root) : H → K) : Submodule K L) := by
    refine le_antisymm ?_ (iSup_le fun α x hx ↦
      TauCeti.mem_positiveNilradical_of_mem_rootSpace H b.base
        ((TauCeti.mem_posRootsFinset _ _ _).mp α.2) hx)
    change (TauCeti.positiveNilradical H b.base).toSubmodule ≤ _
    intro x hx
    change x ∈ TauCeti.positiveNilradical H b.base at hx
    rw [TauCeti.mem_positiveNilradical, TauCeti.rootSpaceSpan_eq_iSup] at hx
    have hsub : (⨆ α : TauCeti.posRoots (IsKilling.rootSystem H) b.base,
        rootSpace H ((α : H.root) : H → K)) ≤
        ⨆ α : TauCeti.posRootsFinset (IsKilling.rootSystem H) b.base,
          rootSpace H ((α : H.root) : H → K) :=
      iSup_le fun α ↦ le_iSup
        (fun β : TauCeti.posRootsFinset (IsKilling.rootSystem H) b.base ↦
          rootSpace H ((β : H.root) : H → K))
        ⟨α.1, (TauCeti.mem_posRootsFinset _ _ _).mpr α.2⟩
    have hx' := hsub hx
    rw [← LieSubmodule.iSup_toSubmodule]
    exact hx'
  change Module.finrank K (TauCeti.positiveNilradical H b.base : Submodule K L) = _
  rw [hsup, TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hindep]
  have h1 (α : TauCeti.posRootsFinset (IsKilling.rootSystem H) b.base) :
      Module.finrank K (rootSpace H ((α : H.root) : H → K) : Submodule K L) = 1 :=
    IsKilling.finrank_rootSpace_eq_one ((α : H.root) : Weight K H L) (H.isNonZero_coe_root α)
  simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one]

/-- Sum of dimensions of the strictly positive principal graded pieces equals `|Φ⁺|`. -/
theorem sum_finrank_principalGrade_eq_card_posRoots {M : ℕ}
    (hM : ∀ m : ℤ, (M : ℤ) < m → b.principalGrade m = ⊥) :
    ∑ m ∈ Finset.Icc (1 : ℕ) M, Module.finrank K (b.principalGrade (m : ℤ)) = b.cardPosRoots := by
  rw [← b.finrank_posNilradical]
  change _ = Module.finrank K (b.posNilradical : Submodule K L)
  rw [b.posNilradical_eq_biSup_principalGrade hM, iSup_subtype']
  have hindep : iSupIndep fun m : Finset.Icc (1 : ℕ) M ↦ b.principalGrade ((m : ℕ) : ℤ) :=
    b.isInternal_principalGrade.submodule_iSupIndep.comp
      (fun a c hab ↦ Subtype.ext (Int.ofNat.inj hab))
  rw [TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hindep]
  exact (Finset.sum_coe_sort (Finset.Icc 1 M)
    (fun m ↦ Module.finrank K (b.principalGrade (m : ℤ)))).symm

end PrincipalGrading

/-! ### Section 3: Canonical homogeneous Kostant slice and exponents -/

section KostantSlice

variable [Fintype ι] (b : LieAlgebra.Basis ι H)

/-- The **canonical Kostant slice direction** `𝔰 = ker (ad E_pr)`. -/
noncomputable def kostantSliceDir : Submodule K L :=
  LinearMap.ker (ad K L b.principalE)

/-- The **canonical Kostant slice** `F_pr + ker (ad E_pr)` as an affine subspace of `L`. -/
noncomputable def kostantSlice : AffineSubspace K L :=
  TauCeti.slodowySlice K b.principalF b.principalE

theorem kostantSliceDir_def : b.kostantSliceDir = LinearMap.ker (ad K L b.principalE) := by
  rw [kostantSliceDir]

theorem kostantSlice_def :
    b.kostantSlice = TauCeti.slodowySlice K b.principalF b.principalE := by
  rw [kostantSlice]

@[simp]
theorem mem_kostantSliceDir {x : L} : x ∈ b.kostantSliceDir ↔ ⁅b.principalE, x⁆ = 0 := by
  simp [kostantSliceDir]

@[simp]
theorem direction_kostantSlice : b.kostantSlice.direction = b.kostantSliceDir :=
  TauCeti.direction_slodowySlice

/-- `L = im (ad F_pr) ⊕ 𝔰`. -/
theorem isCompl_range_ad_principalF_kostantSliceDir :
    IsCompl (LinearMap.range (ad K L b.principalF)) b.kostantSliceDir := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have := b.subsingleton_of_isEmpty
    exact ⟨Submodule.disjoint_def.mpr fun x _ _ ↦ Subsingleton.elim x 0,
      codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun x ↦
        Subsingleton.elim x (0 : L) ▸ Submodule.zero_mem _)⟩
  · exact b.isSl2Triple_principal.symm.isCompl_range_ad_e_ker_ad_f

/-- `ad F_pr` maps `L_{m + 1}` into `L_m`. -/
theorem map_ad_principalF_principalGrade_le (m : ℤ) :
    (b.principalGrade (m + 1)).map (ad K L b.principalF) ≤ b.principalGrade m := by
  rintro _ ⟨x, hx, rfl⟩
  simpa using b.lie_mem_principalGrade b.principalF_mem_principalGrade_neg_one hx

/-- **Graded direct sum** `L_m = [F_pr, L_{m + 1}] ⊕ (𝔰 ∩ L_m)`. -/
theorem principalGrade_eq_map_ad_principalF_sup_kostantSliceDir (m : ℤ) :
    b.principalGrade m =
      (b.principalGrade (m + 1)).map (ad K L b.principalF) ⊔
        (b.kostantSliceDir ⊓ b.principalGrade m) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have := b.subsingleton_of_isEmpty; exact Subsingleton.elim _ _
  · refine le_antisymm ?_ (sup_le (b.map_ad_principalF_principalGrade_le m) inf_le_right)
    have h := b.isSl2Triple_principal.symm.eigenspace_add_two_le_map_toEnd_e_sup_ker_toEnd_f
      (K := K) (M := L) (-(2 * (m + 1) : ℤ) : K)
    have h1 : (-(2 * (m + 1) : ℤ) : K) + 2 = (-(2 * m : ℤ) : K) := by push_cast; ring
    rw [h1] at h
    have heq (k : ℤ) : (toEnd K L L (-b.principalH)).eigenspace (-(2 * k : ℤ) : K) =
        b.principalGrade k := by
      rw [b.principalGrade_eq_eigenspace_principalH k]
      ext x
      simp [ad_apply, toEnd_apply_apply]
    intro x hx
    have hx' : x ∈ (toEnd K L L (-b.principalH)).eigenspace (-(2 * m : ℤ) : K) := by
      rwa [heq m]
    have hmem := h hx'
    rw [heq (m + 1), heq m] at hmem
    simpa only [kostantSliceDir_def, ad_eq_toEnd] using hmem

/-- The two summands `[F_pr, L_{m + 1}]` and `𝔰 ∩ L_m` are disjoint. -/
theorem disjoint_map_ad_principalF_kostantSliceDir (m : ℤ) :
    Disjoint ((b.principalGrade (m + 1)).map (ad K L b.principalF))
      (b.kostantSliceDir ⊓ b.principalGrade m) :=
  b.isCompl_range_ad_principalF_kostantSliceDir.disjoint.mono
    (LinearMap.map_le_range (f := ad K L b.principalF)) inf_le_left

/-- `ad F_pr` is injective on `L_m` for every `m ≥ 1`. -/
theorem disjoint_ker_ad_principalF_principalGrade {m : ℤ} (hm : 1 ≤ m) :
    Disjoint (LinearMap.ker (ad K L b.principalF)) (b.principalGrade m) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have := b.subsingleton_of_isEmpty
    exact Submodule.disjoint_def.mpr fun x _ _ ↦ Subsingleton.elim x 0
  · rw [b.principalGrade_eq_eigenspace_principalH m]
    exact b.isSl2Triple_principal.disjoint_ker_toEnd_f_eigenspace fun n h ↦ by
      have hcast : ((2 * m : ℤ) : K) = ((-(n : ℤ) : ℤ) : K) := by simpa using h
      have := Int.cast_injective hcast
      omega

/-- `ker (ad F_pr) ∩ H = ⊥`. -/
theorem disjoint_ker_ad_principalF_cartan :
    Disjoint (LinearMap.ker (ad K L b.principalF)) (H : Submodule K L) := by
  rw [Submodule.disjoint_def]
  intro x hxf hxH
  have h0 : ⁅(⟨x, hxH⟩ : H), b.principalF⁆ = 0 := by
    rw [LieSubalgebra.coe_bracket_of_module, ← lie_skew, neg_eq_zero]
    exact LinearMap.mem_ker.mp hxf
  have hsum : ∑ i : ι, (-b.baseSupp i ⟨x, hxH⟩) • b.f i = 0 := by
    rw [principalF_def, lie_sum] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [neg_smul, b.baseSupp_apply_smul_f i ⟨x, hxH⟩, neg_neg]
  have hcoeff : ∀ i : ι, b.baseSupp i ⟨x, hxH⟩ = 0 := fun i ↦
    neg_eq_zero.mp (Fintype.linearIndependent_iff.mp (linearIndependent_f b) _ hsum i)
  let := b.isCartanSubalgebra
  let := b.isTriangularizable
  have hx0 : (⟨x, hxH⟩ : H) = 0 := by
    apply b.base.fundamentalCoweightBasis.repr.injective
    ext j
    let i := b.baseSupportEquiv.symm j
    have hi : b.baseSupportEquiv i = j := b.baseSupportEquiv.apply_symm_apply j
    rw [← hi, RootPairing.Base.fundamentalCoweightBasis_repr, map_zero, Finsupp.zero_apply]
    simpa only [RootPairing.root', IsKilling.rootSystem_toLinearMap_apply,
      IsKilling.rootSystem_root_apply, coe_baseSupportEquiv_apply] using hcoeff i
  exact congrArg Subtype.val hx0

private theorem eigenspace_principalH_odd_eq_bot {n : ℤ} (hn : ¬ Even n) :
    (ad K L b.principalH).eigenspace (n : K) = ⊥ := by
  refine le_bot_iff.mp fun v hv ↦ ?_
  have hv' : v ∈ ⨆ m ∈ Set.range (fun k : ℤ ↦ (2 * k : K)),
      (ad K L b.principalH).eigenspace m := by
    have hvtop : v ∈ ⨆ k : ℤ, b.principalGrade k := by
      rw [b.isInternal_principalGrade.submodule_iSup_eq_top]; trivial
    have hle : (⨆ k : ℤ, b.principalGrade k) ≤
        ⨆ m ∈ Set.range (fun k : ℤ ↦ (2 * k : K)), (ad K L b.principalH).eigenspace m := by
      refine iSup_le fun k ↦ ?_
      rw [b.principalGrade_eq_eigenspace_principalH k]
      exact le_iSup₂ (f := fun m (_ : m ∈ Set.range (fun k : ℤ ↦ (2 * k : K))) ↦
        (ad K L b.principalH).eigenspace m) ((2 * k : ℤ) : K) ⟨k, by push_cast; rfl⟩
    exact hle hvtop
  have hdisj : Disjoint ((ad K L b.principalH).eigenspace (n : K))
      (⨆ m ∈ Set.range (fun k : ℤ ↦ (2 * k : K)), (ad K L b.principalH).eigenspace m) := by
    refine (ad K L b.principalH).eigenspaces_iSupIndep.disjoint_biSup ?_
    rintro ⟨m, hm⟩
    have hcast : ((n : ℤ) : K) = ((2 * m : ℤ) : K) := by simpa using hm.symm
    have := Int.cast_injective hcast
    exact absurd ⟨m, by omega⟩ hn
  exact Submodule.disjoint_def.mp hdisj v hv hv'

/-- `ad F_pr` is injective on the positive nilradical `n⁺`. -/
theorem disjoint_ker_ad_principalF_posNilradical :
    Disjoint (LinearMap.ker (ad K L b.principalF)) (b.posNilradical : Submodule K L) := by
  rw [b.posNilradical_eq_iSup_principalGrade]
  refine Submodule.disjoint_def.mpr fun x hxf hxpos ↦ ?_
  have hle_nonpos : LinearMap.ker (ad K L b.principalF) ≤
      ⨆ n : ℕ, b.principalGrade (-(n : ℤ)) := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · have := b.subsingleton_of_isEmpty
      exact fun z _ ↦ (Subsingleton.elim z 0).symm ▸ Submodule.zero_mem _
    · have h := b.isSl2Triple_principal.ker_toEnd_f_eq_iSup_inf_eigenspace (K := K) (M := L)
      rw [← ad_eq_toEnd] at h
      change LinearMap.ker (ad K L b.principalF) ≤ _
      rw [h]
      refine iSup_le fun n ↦ ?_
      by_cases hn : Even n
      · obtain ⟨k, rfl⟩ := hn
        have heq : (ad K L b.principalH).eigenspace (-((k + k : ℕ) : K)) =
            b.principalGrade (-(k : ℤ)) := by
          rw [b.principalGrade_eq_eigenspace_principalH (-(k : ℤ))]; congr 1; push_cast; ring
        exact inf_le_right.trans (heq ▸ le_iSup (fun m : ℕ ↦ b.principalGrade (-(m : ℤ))) k)
      · have hodd : ¬ Even (-(n : ℤ)) := by
          rintro ⟨m, hm⟩
          exact hn ⟨(-m).toNat, by omega⟩
        have hbot := b.eigenspace_principalH_odd_eq_bot hodd
        push_cast at hbot
        rw [hbot, inf_bot_eq]; exact bot_le
  have hset : Disjoint (Set.range fun n : ℕ ↦ -(n : ℤ))
      (Set.range fun m : ℕ ↦ ((m + 1 : ℕ) : ℤ)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ ⟨m, hm⟩
    have hm' : -(n : ℤ) = (m : ℤ) + 1 := by simpa using hm.symm
    omega
  have hdisj_pn := b.isInternal_principalGrade.submodule_iSupIndep.disjoint_biSup_biSup hset
  simp only [iSup_range] at hdisj_pn
  exact Submodule.disjoint_def.mp hdisj_pn x (hle_nonpos hxf) hxpos

/-- `ad F_pr` maps `L_1` onto `H = L_0`, giving a linear isomorphism `L_1 ≃ₗ[K] H`. -/
theorem map_ad_principalF_principalGrade_one :
    (b.principalGrade 1).map (ad K L b.principalF) = b.principalGrade 0 := by
  refine Submodule.eq_of_le_of_finrank_eq (b.map_ad_principalF_principalGrade_le 0) ?_
  have hker : LinearMap.ker ((ad K L b.principalF).domRestrict (b.principalGrade 1)) = ⊥ := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_bot,
      Submodule.mk_eq_zero]
    exact ⟨fun h ↦ Submodule.disjoint_def.mp (b.disjoint_ker_ad_principalF_principalGrade le_rfl)
      x (LinearMap.mem_ker.mpr h) hx, fun h ↦ by simp [h]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker
    ((ad K L b.principalF).domRestrict (b.principalGrade 1))
  rw [hker, finrank_bot, add_zero, LinearMap.range_domRestrict] at hrk
  rw [hrk, b.finrank_principalGrade_one, b.principalGrade_zero_eq]
  change Fintype.card ι = Module.finrank K H
  simpa [Nat.card_eq_fintype_card] using b.finrank_cartan.symm

/-- `ad F_pr` maps `L_{m + 1}` onto `L_m` for every `m ≤ 0`. -/
theorem map_ad_principalF_principalGrade_of_nonpos {m : ℤ} (hm : m ≤ 0) :
    (b.principalGrade (m + 1)).map (ad K L b.principalF) = b.principalGrade m := by
  rcases eq_or_lt_of_le hm with rfl | hlt
  · simpa using b.map_ad_principalF_principalGrade_one
  · rcases isEmpty_or_nonempty ι with hι | hι
    · have := b.subsingleton_of_isEmpty; exact Subsingleton.elim _ _
    · have h := b.isSl2Triple_principal.map_toEnd_f_eigenspace (K := K) (M := L)
        (μ := ((2 * (m + 1) : ℤ) : K)) fun n hn ↦ by
          have hcast : ((2 * m : ℤ) : K) = ((n : ℤ) : K) := by
            push_cast at hn ⊢; linear_combination hn
          have := Int.cast_injective hcast
          omega
      have h1 : ((2 * (m + 1) : ℤ) : K) - 2 = ((2 * m : ℤ) : K) := by push_cast; ring
      rwa [h1, ← ad_eq_toEnd, ← b.principalGrade_eq_eigenspace_principalH (m + 1),
        ← b.principalGrade_eq_eigenspace_principalH m] at h

/-- `𝔰 ∩ L_0 = ⊥`. -/
theorem kostantSliceDir_inf_principalGrade_zero :
    b.kostantSliceDir ⊓ b.principalGrade 0 = ⊥ := by
  have hdisj := b.disjoint_map_ad_principalF_kostantSliceDir 0
  rw [zero_add, b.map_ad_principalF_principalGrade_one] at hdisj
  exact disjoint_self.mp (hdisj.mono_left inf_le_right)

/-- `𝔰` is the direct sum of its strictly positive homogeneous pieces `𝔰 ∩ L_m` (`m ≥ 1`). -/
theorem kostantSliceDir_eq_iSup_inf_principalGrade :
    b.kostantSliceDir = ⨆ n : ℕ, b.kostantSliceDir ⊓ b.principalGrade ((n + 1 : ℕ) : ℤ) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have := b.subsingleton_of_isEmpty; exact Subsingleton.elim _ _
  · refine le_antisymm ?_ (iSup_le fun _ ↦ inf_le_left)
    have h := b.isSl2Triple_principal.ker_toEnd_e_eq_iSup_inf_eigenspace (K := K) (M := L)
    rw [← ad_eq_toEnd] at h
    change LinearMap.ker (ad K L b.principalE) ≤ _
    rw [h]
    refine iSup_le fun n ↦ ?_
    by_cases hn : Even n
    · obtain ⟨k, rfl⟩ := hn
      have heq : (ad K L b.principalH).eigenspace ((k + k : ℕ) : K) =
          b.principalGrade (k : ℤ) := by
        rw [b.principalGrade_eq_eigenspace_principalH (k : ℤ)]; congr 1; push_cast; ring
      rw [heq]
      cases k with
      | zero =>
        change b.kostantSliceDir ⊓ b.principalGrade 0 ≤ _
        rw [b.kostantSliceDir_inf_principalGrade_zero]; exact bot_le
      | succ k =>
        exact le_iSup (fun m : ℕ ↦ b.kostantSliceDir ⊓ b.principalGrade ((m + 1 : ℕ) : ℤ)) k
    · have hbot := b.eigenspace_principalH_odd_eq_bot (n := (n : ℤ)) (by
        rintro ⟨m, hm⟩; exact hn ⟨m.toNat, by omega⟩)
      rw [Int.cast_natCast] at hbot
      rw [hbot, inf_bot_eq]; exact bot_le

/-- `𝔰 ⊆ n⁺`: the Kostant slice direction lies inside the positive nilradical. -/
theorem kostantSliceDir_le_posNilradical :
    b.kostantSliceDir ≤ (b.posNilradical : Submodule K L) := by
  rw [b.kostantSliceDir_eq_iSup_inf_principalGrade, b.posNilradical_eq_iSup_principalGrade]
  exact iSup_mono fun _ ↦ inf_le_right

/-- Dimension relation in each positive degree:
`dim (𝔰 ∩ L_m) + dim L_{m + 1} = dim L_m` for every `m ≥ 1`. -/
theorem finrank_kostantSliceDir_inf_add (m : ℕ) (hm : 1 ≤ m) :
    Module.finrank K ↥(b.kostantSliceDir ⊓ b.principalGrade (m : ℤ)) +
      Module.finrank K (b.principalGrade ((m + 1 : ℕ) : ℤ)) =
      Module.finrank K (b.principalGrade (m : ℤ)) := by
  have hsup := b.principalGrade_eq_map_ad_principalF_sup_kostantSliceDir (m : ℤ)
  have hdisj := b.disjoint_map_ad_principalF_kostantSliceDir (m : ℤ)
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq
    ((b.principalGrade ((m : ℤ) + 1)).map (ad K L b.principalF))
    (b.kostantSliceDir ⊓ b.principalGrade (m : ℤ))
  rw [← hsup, hdisj.eq_bot, finrank_bot, add_zero] at hadd
  have hker : LinearMap.ker ((ad K L b.principalF).domRestrict (b.principalGrade ((m : ℤ) + 1))) =
      ⊥ := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_bot,
      Submodule.mk_eq_zero]
    exact ⟨fun h ↦ Submodule.disjoint_def.mp
      (b.disjoint_ker_ad_principalF_principalGrade (by omega))
      x (LinearMap.mem_ker.mpr h) hx, fun h ↦ by simp [h]⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker
    ((ad K L b.principalF).domRestrict (b.principalGrade ((m : ℤ) + 1)))
  rw [hker, finrank_bot, add_zero, LinearMap.range_domRestrict] at hrk
  have hcast : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
  rw [hcast, ← hrk]
  omega

/-- Truncated direct-sum decomposition of `𝔰` up to any upper bound `M`. -/
theorem kostantSliceDir_eq_biSup_inf_principalGrade {M : ℕ}
    (hM : ∀ m : ℤ, (M : ℤ) < m → b.principalGrade m = ⊥) :
    b.kostantSliceDir =
      ⨆ m ∈ Finset.Icc (1 : ℕ) M, b.kostantSliceDir ⊓ b.principalGrade (m : ℤ) := by
  refine le_antisymm ?_ (iSup₂_le fun _ _ ↦ inf_le_left)
  nth_rw 1 [b.kostantSliceDir_eq_iSup_inf_principalGrade]
  refine iSup_le fun n ↦ ?_
  by_cases hn : n + 1 ≤ M
  · exact le_iSup₂ (f := fun m (_ : m ∈ Finset.Icc 1 M) ↦
      b.kostantSliceDir ⊓ b.principalGrade (m : ℤ)) (n + 1) (Finset.mem_Icc.mpr ⟨by omega, hn⟩)
  · rw [hM _ (by omega), inf_bot_eq]; exact bot_le

/-- `dim 𝔰 = |ι|`. -/
theorem finrank_kostantSliceDir :
    Module.finrank K b.kostantSliceDir = Fintype.card ι := by
  obtain ⟨M, hM⟩ := b.exists_principalGrade_eq_bot
  have hM' : ∀ m : ℤ, (M : ℤ) < m → b.principalGrade m = ⊥ :=
    fun m hm ↦ hM m (lt_of_lt_of_le hm (le_abs_self m))
  have hsum_s : Module.finrank K b.kostantSliceDir =
      ∑ m ∈ Finset.Icc (1 : ℕ) M,
        Module.finrank K ↥(b.kostantSliceDir ⊓ b.principalGrade (m : ℤ)) := by
    have hbi : b.kostantSliceDir =
        ⨆ m : Finset.Icc (1 : ℕ) M, b.kostantSliceDir ⊓ b.principalGrade ((m : ℕ) : ℤ) := by
      simpa only [iSup_subtype'] using b.kostantSliceDir_eq_biSup_inf_principalGrade hM'
    have hindep : iSupIndep fun m : Finset.Icc (1 : ℕ) M ↦
        b.kostantSliceDir ⊓ b.principalGrade ((m : ℕ) : ℤ) :=
      (b.isInternal_principalGrade.submodule_iSupIndep.comp
        (fun a c hab ↦ Subtype.ext (Int.ofNat.inj hab))).mono fun _ ↦ inf_le_right
    have heq : Module.finrank K b.kostantSliceDir =
        Module.finrank K ↥(⨆ m : Finset.Icc (1 : ℕ) M,
          b.kostantSliceDir ⊓ b.principalGrade ((m : ℕ) : ℤ)) :=
      LinearEquiv.finrank_eq (LinearEquiv.ofEq _ _ hbi)
    rw [heq, TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep hindep]
    exact Finset.sum_coe_sort (Finset.Icc 1 M)
      (fun m ↦ Module.finrank K ↥(b.kostantSliceDir ⊓ b.principalGrade (m : ℤ)))
  rw [hsum_s]
  set d : ℕ → ℕ := fun m ↦ Module.finrank K (b.principalGrade (m : ℤ))
  have htele : ∀ N : ℕ,
      (∑ m ∈ Finset.Icc 1 N,
        Module.finrank K ↥(b.kostantSliceDir ⊓ b.principalGrade (m : ℤ))) + d (N + 1) = d 1 := by
    intro N
    induction N with
    | zero => simp [d]
    | succ N ih =>
      have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hstep := b.finrank_kostantSliceDir_inf_add (N + 1) (by omega)
      dsimp only [d] at hstep ih ⊢
      omega
  have hM1 : d (M + 1) = 0 := by
    have hbot : b.principalGrade ((M + 1 : ℕ) : ℤ) = ⊥ := hM' _ (by omega)
    dsimp only [d]
    rw [hbot, finrank_bot]
  have hd1 : d 1 = Fintype.card ι := by simpa [d] using b.finrank_principalGrade_one
  have := htele M
  omega

/-- Existence of a homogeneous basis `(s_a)_{a ∈ ι}` of `𝔰 = ker (ad E_pr)` with positive integer
degrees (exponents) `e_a ≥ 1` summing to `|Φ⁺|`. -/
theorem exists_homogeneous_basis_kostantSliceDir :
    ∃ (s : Module.Basis ι K b.kostantSliceDir) (e : ι → ℕ),
      (∀ a, 1 ≤ e a) ∧
      (∀ a, (s a : L) ∈ b.principalGrade (e a : ℤ)) ∧
      ∑ a : ι, e a = b.cardPosRoots := by
  classical
  obtain ⟨M, hM⟩ := b.exists_principalGrade_eq_bot
  have hM' : ∀ m : ℤ, (M : ℤ) < m → b.principalGrade m = ⊥ :=
    fun m hm ↦ hM m (lt_of_lt_of_le hm (le_abs_self m))
  let S (m : Finset.Icc (1 : ℕ) M) : Submodule K b.kostantSliceDir :=
    (b.kostantSliceDir ⊓ b.principalGrade ((m : ℕ) : ℤ)).comap b.kostantSliceDir.subtype
  have hS_indep : iSupIndep S := by
    have hind : iSupIndep fun m : Finset.Icc (1 : ℕ) M ↦
        b.kostantSliceDir ⊓ b.principalGrade ((m : ℕ) : ℤ) :=
      (b.isInternal_principalGrade.submodule_iSupIndep.comp
        (fun a c hab ↦ Subtype.ext (Int.ofNat.inj hab))).mono fun _ ↦ inf_le_right
    rw [iSupIndep_def] at hind ⊢
    intro i
    rw [Submodule.disjoint_def]
    intro x hxi hxrest
    have hmap : Submodule.map b.kostantSliceDir.subtype
        (⨆ (j : Finset.Icc (1 : ℕ) M) (_ : j ≠ i), S j) ≤
        ⨆ (j : Finset.Icc (1 : ℕ) M) (_ : j ≠ i),
          (b.kostantSliceDir ⊓ b.principalGrade ((j : ℕ) : ℤ)) := by
      simp_rw [Submodule.map_iSup]
      exact iSup_le fun j ↦ iSup_le fun hj ↦ (Submodule.map_comap_le _ _).trans
        (le_iSup₂ (f := fun (j : Finset.Icc (1 : ℕ) M) (_ : j ≠ i) ↦
          b.kostantSliceDir ⊓ b.principalGrade ((j : ℕ) : ℤ)) j hj)
    exact Subtype.ext (Submodule.disjoint_def.mp (hind i) (x : L) hxi (hmap ⟨x, hxrest, rfl⟩))
  have hS_top : ⨆ m, S m = ⊤ := by
    refine top_unique fun x _ ↦ ?_
    have hx : (x : L) ∈ ⨆ m : Finset.Icc (1 : ℕ) M,
        b.kostantSliceDir ⊓ b.principalGrade ((m : ℕ) : ℤ) := by
      have hbi : b.kostantSliceDir =
          ⨆ m : Finset.Icc (1 : ℕ) M, b.kostantSliceDir ⊓ b.principalGrade ((m : ℕ) : ℤ) := by
        simpa only [iSup_subtype'] using b.kostantSliceDir_eq_biSup_inf_principalGrade hM'
      exact hbi ▸ x.2
    have hmap : Submodule.map b.kostantSliceDir.subtype (⨆ m, S m) =
        ⨆ m : Finset.Icc (1 : ℕ) M, b.kostantSliceDir ⊓ b.principalGrade ((m : ℕ) : ℤ) := by
      rw [Submodule.map_iSup]
      exact iSup_congr fun m ↦ by
        rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr inf_le_left]
    rw [← hmap] at hx
    obtain ⟨y, hy, hyx⟩ := hx
    rwa [Subtype.ext hyx] at hy
  have hInt : DirectSum.IsInternal S :=
    (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top S).mpr ⟨hS_indep, hS_top⟩
  let bm (m : Finset.Icc (1 : ℕ) M) : Module.Basis (Fin (Module.finrank K (S m))) K (S m) :=
    Module.finBasis K (S m)
  let bDS := hInt.collectedBasis bm
  have hcard : Fintype.card (Σ m : Finset.Icc (1 : ℕ) M, Fin (Module.finrank K (S m))) =
      Fintype.card ι := by
    rw [← Nat.card_eq_fintype_card, ← Module.finrank_eq_nat_card_basis bDS,
      b.finrank_kostantSliceDir]
  let eqv : ι ≃ Σ m : Finset.Icc (1 : ℕ) M, Fin (Module.finrank K (S m)) :=
    (Fintype.equivOfCardEq hcard).symm
  refine ⟨bDS.reindex eqv.symm, fun a ↦ (eqv a).1.1, fun a ↦ (Finset.mem_Icc.mp (eqv a).1.2).1,
    fun a ↦ ?_, ?_⟩
  · have hmem := hInt.collectedBasis_mem bm (eqv a)
    simpa [bDS, Module.Basis.reindex_apply] using hmem.2
  · have hsum_eq : ∑ a : ι, (eqv a).1.1 =
        ∑ m : Finset.Icc (1 : ℕ) M, (m : ℕ) * Module.finrank K (S m) := by
      rw [eqv.sum_comp (fun p : Σ m : Finset.Icc (1 : ℕ) M, Fin (Module.finrank K (S m)) ↦ p.1.1),
        Fintype.sum_sigma]
      simp [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsum_eq]
    have hS_finrank (m : Finset.Icc (1 : ℕ) M) :
        Module.finrank K (S m) =
          Module.finrank K ↥(b.kostantSliceDir ⊓ b.principalGrade ((m : ℕ) : ℤ)) := by
      have heq : Submodule.map b.kostantSliceDir.subtype (S m) =
          b.kostantSliceDir ⊓ b.principalGrade ((m : ℕ) : ℤ) := by
        rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr inf_le_left]
      rw [← heq]
      exact (Submodule.equivMapOfInjective b.kostantSliceDir.subtype
        (Submodule.injective_subtype _) (S m)).finrank_eq
    simp_rw [hS_finrank]
    rw [Finset.sum_coe_sort (Finset.Icc 1 M)
      (fun m ↦ m * Module.finrank K ↥(b.kostantSliceDir ⊓ b.principalGrade (m : ℤ))),
      ← b.sum_finrank_principalGrade_eq_card_posRoots hM']
    set d : ℕ → ℕ := fun m ↦ Module.finrank K (b.principalGrade (m : ℤ))
    have hsbp : ∀ N : ℕ,
        (∑ m ∈ Finset.Icc 1 N,
          m * Module.finrank K ↥(b.kostantSliceDir ⊓ b.principalGrade (m : ℤ))) +
          N * d (N + 1) = ∑ m ∈ Finset.Icc 1 N, d m := by
      intro N
      induction N with
      | zero => simp [d]
      | succ N ih =>
        have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have hstep := b.finrank_kostantSliceDir_inf_add (N + 1) (by omega)
        have hmul : (N + 1) * Module.finrank K
            ↥(b.kostantSliceDir ⊓ b.principalGrade ((N + 1 : ℕ) : ℤ)) +
            (N + 1) * d (N + 2) = (N + 1) * d (N + 1) := by
          dsimp only [d]
          rw [← Nat.mul_add, show N + 2 = N + 1 + 1 from rfl, hstep]
        dsimp only [d] at ih hmul ⊢
        have hadd : (N + 1) * d (N + 1) = d (N + 1) + N * d (N + 1) := by ring
        have hcast : ((N + 1 + 1 : ℕ) : ℤ) = ((N + 2 : ℕ) : ℤ) := rfl
        set t : ℕ := Module.finrank K ↥(b.kostantSliceDir ⊓ b.principalGrade ((N + 1 : ℕ) : ℤ))
        calc (N + 1) * t +
            (∑ m ∈ Finset.Icc 1 N,
              m * Module.finrank K ↥(b.kostantSliceDir ⊓ b.principalGrade (m : ℤ))) +
            (N + 1) * Module.finrank K ↥(b.principalGrade ((N + 1 + 1 : ℕ) : ℤ))
          _ = ((N + 1) * t + (N + 1) * d (N + 2)) +
              ∑ m ∈ Finset.Icc 1 N,
                m * Module.finrank K ↥(b.kostantSliceDir ⊓ b.principalGrade (m : ℤ)) := by
              rw [hcast]; dsimp only [d]; ring
          _ = d (N + 1) + (∑ m ∈ Finset.Icc 1 N,
                m * Module.finrank K ↥(b.kostantSliceDir ⊓ b.principalGrade (m : ℤ))) +
                N * d (N + 1) := by rw [hmul, hadd]; ring
          _ = Module.finrank K ↥(b.principalGrade ((N + 1 : ℕ) : ℤ)) +
              ∑ m ∈ Finset.Icc 1 N, Module.finrank K ↥(b.principalGrade (m : ℤ)) := by
              rw [add_assoc, ih]
    have hM1 : d (M + 1) = 0 := by
      have hbot : b.principalGrade ((M + 1 : ℕ) : ℤ) = ⊥ := hM' _ (by omega)
      dsimp only [d]
      rw [hbot, finrank_bot]
    have := hsbp M
    rw [hM1, mul_zero, add_zero] at this
    exact this

/-- A chosen homogeneous basis of `𝔰 = ker (ad E_pr)` indexed by `ι`. -/
noncomputable def kostantSliceBasis : Module.Basis ι K b.kostantSliceDir :=
  b.exists_homogeneous_basis_kostantSliceDir.choose

/-- The **exponents** `e_a ≥ 1` of the homogeneous basis `b.kostantSliceBasis` of `𝔰`. -/
noncomputable def kostantExponent : ι → ℕ :=
  b.exists_homogeneous_basis_kostantSliceDir.choose_spec.choose

/-- Every Kostant exponent is at least `1`. -/
theorem one_le_kostantExponent (a : ι) : 1 ≤ b.kostantExponent a :=
  b.exists_homogeneous_basis_kostantSliceDir.choose_spec.choose_spec.1 a

/-- Each basis vector `b.kostantSliceBasis a` has principal degree `b.kostantExponent a`. -/
theorem kostantSliceBasis_mem_principalGrade (a : ι) :
    (b.kostantSliceBasis a : L) ∈ b.principalGrade (b.kostantExponent a : ℤ) :=
  b.exists_homogeneous_basis_kostantSliceDir.choose_spec.choose_spec.2.1 a

/-- The sum of the Kostant exponents equals the number of positive roots `|Φ⁺|`. -/
theorem sum_kostantExponent_eq_card_posRoots :
    ∑ a : ι, b.kostantExponent a = b.cardPosRoots :=
  b.exists_homogeneous_basis_kostantSliceDir.choose_spec.choose_spec.2.2

/-- Each `b.kostantSliceBasis a` lies in `ker (ad E_pr)`. -/
@[simp]
theorem lie_principalE_kostantSliceBasis (a : ι) :
    ⁅b.principalE, (b.kostantSliceBasis a : L)⁆ = 0 :=
  b.mem_kostantSliceDir.mp (b.kostantSliceBasis a).2

end KostantSlice

end LieAlgebra.Basis
