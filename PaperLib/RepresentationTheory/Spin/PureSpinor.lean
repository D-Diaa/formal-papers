module

public import PaperLib.RepresentationTheory.Spin.ChevalleyForm
public import TauCeti.RepresentationTheory.Spin.Equivariance

import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.CliffordAlgebra.Contraction
import TauCeti.LinearAlgebra.CliffordAlgebra.Grading
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.Dimension
import TauCeti.LinearAlgebra.ExteriorAlgebra.Subspace
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Cartan–Chevalley Pure Spinors and Maximal Totally Isotropic Annihilators

For a commutative ring `K` and a polarized quadratic `K`-module `(V, Q)` with polarization
`P : SpinPolarizationData Q`, each spinor `s : ExteriorAlgebra K P.W` determines its Clifford
annihilator (spinor null space) `P.spinorNullSpace s ≤ V`. Over a field `K`, `P.IsPureSpinor s`
asserts `s ≠ 0`, `FiniteDimensional K P.W`, and `finrank K (P.spinorNullSpace s) = finrank K P.W`.

This module develops:
1. **Spinor null spaces, total isotropy, equivariance, and Witt-index bound**:
   scalar annihilation `Q v • s = 0` and `polar Q u v • s = 0` over any commutative ring, total
   isotropy of `P.spinorNullSpace s` (`s ≠ 0`) when `P.W` is free over a domain `K`, `Pin(Q)` and
   `Spin(Q)` equivariance when `2` is invertible, and the characteristic-free dimension bound
   `finrank K (P.spinorNullSpace s) ≤ finrank K P.W` (`P.line = ⊥`, `s ≠ 0`) over any field `K`
   together with scalar, `Pin(Q)`, and `Spin(Q)` invariance of pure spinors.
2. **Exterior basis monomial pure spinors**:
   for an even polarization (`P.line = ⊥`) and finite linearly ordered basis
   `b : Module.Basis ι K P.W`, the exact direct-sum decomposition of
   `P.spinorNullSpace (b.ExteriorAlgebra T)` over any commutative ring `K`, vacuum and top-form
   specializations `P.spinorNullSpace 1 = P.W'` and
   `P.spinorNullSpace (b.ExteriorAlgebra univ) = P.W`,
   purity `P.IsPureSpinor (b.ExteriorAlgebra T)`, and intersection dimension
   `finrank K ↥(P.spinorNullSpace (b.ExteriorAlgebra T) ⊓ P.W) = T.card`.
3. **Cartan hyperbolic-pair orthogonality**:
   vanishing of both Chevalley bilinear forms `P.chevalleyRevForm b s t` and
   `P.chevalleyStarForm b s t` whenever `P.spinorNullSpace s ⊓ P.spinorNullSpace t` admits a vector
   with a polar-dual partner (`polar Q v u = 1`), and consequent Chevalley self-isotropy of every
   spinor with nonzero null space (in particular every pure spinor in positive rank) over a field.
   Rank-four chiral impurity and low-rank automatic chiral purity are established in
   `PaperLib.RepresentationTheory.Spin.ChiralPurity`.

## Main declarations

- `TauCeti.SpinPolarizationData.spinorNullSpace`,
  `TauCeti.SpinPolarizationData.IsPureSpinor`
- `TauCeti.SpinPolarizationData.quadraticForm_smul_eq_zero_of_mem_spinorNullSpace`,
  `TauCeti.SpinPolarizationData.polar_smul_eq_zero_of_mem_spinorNullSpace`,
  `TauCeti.SpinPolarizationData.isTotallyIsotropic_spinorNullSpace`,
  `TauCeti.SpinPolarizationData.spinorNullSpace_pinRep_apply`,
  `TauCeti.SpinPolarizationData.spinorNullSpace_spinRep_apply`,
  `TauCeti.SpinPolarizationData.finrank_spinorNullSpace_le_finrank_W`,
  `TauCeti.SpinPolarizationData.IsPureSpinor.pinRep`,
  `TauCeti.SpinPolarizationData.IsPureSpinor.spinRep`
- `TauCeti.SpinPolarizationData.mem_spinorNullSpace_exteriorAlgebra_iff`,
  `TauCeti.SpinPolarizationData.spinorNullSpace_exteriorAlgebra`,
  `TauCeti.SpinPolarizationData.spinorNullSpace_one`,
  `TauCeti.SpinPolarizationData.spinorNullSpace_exteriorAlgebra_univ`,
  `TauCeti.SpinPolarizationData.isPureSpinor_exteriorAlgebra`,
  `TauCeti.SpinPolarizationData.finrank_spinorNullSpace_exteriorAlgebra_inf_W`
- `TauCeti.SpinPolarizationData.chevalleyRevForm_eq_zero_of_mem_spinorNullSpace`,
  `TauCeti.SpinPolarizationData.chevalleyStarForm_eq_zero_of_mem_spinorNullSpace`,
  `TauCeti.SpinPolarizationData.chevalleyRevForm_self_eq_zero_of_spinorNullSpace_ne_bot`,
  `TauCeti.SpinPolarizationData.chevalleyStarForm_self_eq_zero_of_spinorNullSpace_ne_bot`,
  `TauCeti.SpinPolarizationData.IsPureSpinor.chevalleyRevForm_self_eq_zero`,
  `TauCeti.SpinPolarizationData.IsPureSpinor.chevalleyStarForm_self_eq_zero`
-/

public section

open CliffordAlgebra Module

namespace TauCeti.SpinPolarizationData

section CommRing

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)

/-- The **spinor null space** (or **Clifford annihilator**) `N_P(s) ≤ V` of a spinor
`s : ExteriorAlgebra K P.W`, consisting of all vectors `v : V` whose Clifford operator
`spinAction Q P (ι Q v)` annihilates `s`. -/
noncomputable def spinorNullSpace (s : ExteriorAlgebra K P.W) : Submodule K V :=
  LinearMap.ker (((spinAction Q P).toLinearMap.comp (CliffordAlgebra.ι Q)).flip s)

/-- Defining formula for `TauCeti.SpinPolarizationData.spinorNullSpace` as a linear kernel. -/
theorem spinorNullSpace_def (s : ExteriorAlgebra K P.W) :
    P.spinorNullSpace s =
      LinearMap.ker (((spinAction Q P).toLinearMap.comp (CliffordAlgebra.ι Q)).flip s) :=
  (rfl)

/-- A vector `v` lies in `P.spinorNullSpace s` iff `spinAction Q P (ι Q v) s = 0`. -/
@[simp, grind =]
theorem mem_spinorNullSpace_iff {s : ExteriorAlgebra K P.W} {v : V} :
    v ∈ P.spinorNullSpace s ↔ spinAction Q P (CliffordAlgebra.ι Q v) s = 0 :=
  Iff.rfl

/-- The spinor null space of the zero spinor is the entire ambient module `V`. -/
@[simp]
theorem spinorNullSpace_zero : P.spinorNullSpace 0 = ⊤ :=
  Submodule.eq_top_iff'.mpr fun v ↦ by rw [mem_spinorNullSpace_iff, map_zero]

/-- Negating a spinor leaves its spinor null space unchanged. -/
@[simp]
theorem spinorNullSpace_neg (s : ExteriorAlgebra K P.W) :
    P.spinorNullSpace (-s) = P.spinorNullSpace s := by
  ext v; simp

/-- Scaling a spinor by a unit scalar `a` leaves its spinor null space unchanged. -/
theorem spinorNullSpace_smul_of_isUnit {a : K} (ha : IsUnit a) (s : ExteriorAlgebra K P.W) :
    P.spinorNullSpace (a • s) = P.spinorNullSpace s := by
  ext v
  rw [mem_spinorNullSpace_iff, mem_spinorNullSpace_iff, map_smul, ha.smul_eq_zero]

/-- **Quadratic annihilation on `spinorNullSpace`**: if `v ∈ P.spinorNullSpace s`, then
`Q v • s = 0` in `ExteriorAlgebra K P.W`. -/
theorem quadraticForm_smul_eq_zero_of_mem_spinorNullSpace {s : ExteriorAlgebra K P.W} {v : V}
    (hv : v ∈ P.spinorNullSpace s) : Q v • s = 0 := by
  have hsq : spinAction Q P (ι Q v * ι Q v) s = 0 := by
    rw [map_mul, mul_apply_eq_comp, (P.mem_spinorNullSpace_iff).mp hv, map_zero]
  rwa [ι_sq_scalar, AlgHom.commutes, Module.algebraMap_end_apply] at hsq

/-- **Polar annihilation on `spinorNullSpace`**: if `u, v ∈ P.spinorNullSpace s`, then
`QuadraticMap.polar Q u v • s = 0` in `ExteriorAlgebra K P.W`. -/
theorem polar_smul_eq_zero_of_mem_spinorNullSpace {s : ExteriorAlgebra K P.W} {u v : V}
    (hu : u ∈ P.spinorNullSpace s) (hv : v ∈ P.spinorNullSpace s) :
    QuadraticMap.polar Q u v • s = 0 := by
  rw [QuadraticMap.polar, sub_smul, sub_smul,
    P.quadraticForm_smul_eq_zero_of_mem_spinorNullSpace (add_mem hu hv),
    P.quadraticForm_smul_eq_zero_of_mem_spinorNullSpace hu,
    P.quadraticForm_smul_eq_zero_of_mem_spinorNullSpace hv, sub_zero, sub_zero]

/-- When `P.line = ⊥`, the polar bilinear form `Q.polarBilin` is nondegenerate over every
commutative ring `K` (including characteristic `2`). -/
theorem polarBilin_nondegenerate_of_line_eq_bot (hline : P.line = ⊥) :
    LinearMap.BilinForm.Nondegenerate Q.polarBilin := by
  have hleft : LinearMap.SeparatingLeft Q.polarBilin := fun v hv ↦ by
    obtain ⟨⟨⟨x, y⟩, z⟩, rfl⟩ := P.decompositionEquiv.surjective v
    have hz : (z : V) = 0 := Submodule.mem_bot K |>.mp (hline ▸ z.2)
    rw [P.decompositionEquiv_apply, hz, add_zero]
    have hx : x = 0 := P.pairing_separatingLeft x fun y' ↦ by
      simpa [QuadraticMap.polar_add_left, P.polar_W'_eq_zero] using hv y'
    have hy : y = 0 := P.pairing_separatingRight y fun x' ↦ by
      simpa [QuadraticMap.polar_add_left, P.polar_W_eq_zero, QuadraticMap.polar_comm Q y x']
        using hv x'
    simp [hx, hy]
  exact ⟨hleft, fun v hv ↦ hleft v fun w ↦ by simpa [QuadraticMap.polar_comm] using hv w⟩

end CommRing

section DomainFree

variable {K V : Type*} [CommRing K] [IsDomain K] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q) [Module.Free K P.W]

/-- **Total isotropy of nonzero spinor null spaces**: when `P.W` is free over an integral domain
`K`, `P.spinorNullSpace s` is totally isotropic for `Q` for every nonzero spinor `s ≠ 0`. -/
theorem isTotallyIsotropic_spinorNullSpace {s : ExteriorAlgebra K P.W} (hs : s ≠ 0) :
    Q.IsTotallyIsotropic (P.spinorNullSpace s) :=
  QuadraticMap.isTotallyIsotropic_iff.mpr fun _ hv ↦
    (smul_eq_zero.mp (P.quadraticForm_smul_eq_zero_of_mem_spinorNullSpace hv)).resolve_right hs

/-- When `P.W` is free over an integral domain `K` and `s ≠ 0`, `QuadraticMap.polar Q` vanishes on
all pairs of vectors in `P.spinorNullSpace s`. -/
theorem polar_eq_zero_of_mem_spinorNullSpace {s : ExteriorAlgebra K P.W} (hs : s ≠ 0)
    {u v : V} (hu : u ∈ P.spinorNullSpace s) (hv : v ∈ P.spinorNullSpace s) :
    QuadraticMap.polar Q u v = 0 :=
  (P.isTotallyIsotropic_spinorNullSpace hs).polar_eq_zero hu hv

end DomainFree

section Equivariance

variable {K V : Type*} [CommRing K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)

/-- **Pin equivariance of `spinorNullSpace`**: for every `g : pinGroup Q` and spinor `s`,
`N_P(ρ_Pin(g) s)` is the image of `N_P(s)` under twisted conjugation `pinToOrthogonal Q g`. -/
theorem spinorNullSpace_pinRep_apply (g : pinGroup Q) (s : ExteriorAlgebra K P.W) :
    P.spinorNullSpace (pinRep Q P g s) =
      (P.spinorNullSpace s).map
        ((pinToOrthogonal Q g : QuadraticMap.orthogonalGroup Q) : V ≃ₗ[K] V).toLinearMap := by
  obtain ⟨p, hp⟩ := pinGroup.exists_mem_evenOdd g.2
  let e : V ≃ₗ[K] V := (pinToOrthogonal Q g : QuadraticMap.orthogonalGroup Q)
  have hinj : Function.Injective (pinRep Q P g) := fun x y hxy ↦ by
    have h := congrArg (pinRep Q P g⁻¹) hxy
    rwa [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one,
      one_apply_eq_self, one_apply_eq_self] at h
  have hkey (v : V) : e v ∈ P.spinorNullSpace (pinRep Q P g s) ↔ v ∈ P.spinorNullSpace s := by
    have heq := LinearMap.congr_fun (pinRep_mul_spinAction_ι P g hp v) s
    rw [mul_apply_eq_comp, LinearMap.smul_apply, mul_apply_eq_comp] at heq
    rw [mem_spinorNullSpace_iff, mem_spinorNullSpace_iff]
    refine ⟨fun hev ↦ ?_, fun hv ↦ ?_⟩
    · change _ = ((-1 : ℤˣ) ^ p) • spinAction Q P (ι Q (e v)) (pinRep Q P g s) at heq
      rw [hev, smul_zero] at heq
      exact hinj (heq.trans (map_zero _).symm)
    · change _ = ((-1 : ℤˣ) ^ p) • spinAction Q P (ι Q (e v)) (pinRep Q P g s) at heq
      rw [hv, map_zero] at heq
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ p) with hsgn | hsgn
      · rwa [hsgn, one_smul, eq_comm] at heq
      · rw [hsgn, Units.neg_smul, one_smul, eq_comm, neg_eq_zero] at heq
        exact heq
  ext w
  rw [Submodule.mem_map]
  refine ⟨fun hw ↦ ⟨e.symm w, (hkey (e.symm w)).mp (by rwa [e.apply_symm_apply]),
    e.apply_symm_apply w⟩, ?_⟩
  · rintro ⟨v, hv, rfl⟩
    exact (hkey v).mpr hv

/-- **Spin equivariance of `spinorNullSpace`** via `spinToSpecialOrthogonal`. -/
theorem spinorNullSpace_spinRep_apply (g : spinGroup Q) (s : ExteriorAlgebra K P.W) :
    P.spinorNullSpace (spinRep Q P g s) =
      (P.spinorNullSpace s).map
        ((spinToSpecialOrthogonal Q g : QuadraticMap.specialOrthogonalGroup Q) :
          V ≃ₗ[K] V).toLinearMap := by
  have h := P.spinorNullSpace_pinRep_apply (spinToPin Q g) s
  have heq : ((pinToOrthogonal Q (spinToPin Q g) : QuadraticMap.orthogonalGroup Q) :
      V ≃ₗ[K] V).toLinearMap =
      ((spinToSpecialOrthogonal Q g : QuadraticMap.specialOrthogonalGroup Q) :
        V ≃ₗ[K] V).toLinearMap := by
    ext v
    rw [LinearEquiv.coe_coe, LinearEquiv.coe_coe, pinToOrthogonal_spinToPin,
      coe_spinToOrthogonal_apply, coe_spinToSpecialOrthogonal_apply]
  simpa only [_root_.TauCeti.pinRep_apply, _root_.TauCeti.spinRep_apply,
    coe_spinToPin_apply, heq] using h

/-- **Spin equivariance of `spinorNullSpace`** expressed directly with `spinVectorAction`. -/
theorem spinorNullSpace_spinRep_apply_spinVectorAction (g : spinGroup Q)
    (s : ExteriorAlgebra K P.W) :
    P.spinorNullSpace (spinRep Q P g s) =
      (P.spinorNullSpace s).map (spinVectorAction Q g).toLinearMap := by
  rw [P.spinorNullSpace_spinRep_apply g s]
  congr 1
  ext v
  exact coe_spinToSpecialOrthogonal_apply Q g v

end Equivariance

section FieldPureSpinor

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)

/-- Over a field `K`, scaling a spinor by a nonzero scalar `a ≠ 0` preserves its null space. -/
theorem spinorNullSpace_smul {a : K} (ha : a ≠ 0) (s : ExteriorAlgebra K P.W) :
    P.spinorNullSpace (a • s) = P.spinorNullSpace s :=
  P.spinorNullSpace_smul_of_isUnit ha.isUnit s

private lemma finiteDimensional_V_of_W [FiniteDimensional K P.W] : FiniteDimensional K V := by
  have : Module.Finite K P.W' := .equiv P.pairingEquiv.symm
  have : Module.Finite K P.line := .of_injective P.lineCoordinate P.lineCoordinate_injective
  exact .equiv P.decompositionEquiv

/-- A spinor `s : ExteriorAlgebra K P.W` over a field `K` with `P.W` finite-dimensional is a
**Cartan–Chevalley pure spinor** if `s ≠ 0` and `finrank K (P.spinorNullSpace s) = finrank K P.W`
(requiring `FiniteDimensional K P.W` explicitly so infinite-dimensional `finrank = 0` defaults are
never vacuously pure). -/
def IsPureSpinor (s : ExteriorAlgebra K P.W) : Prop :=
  s ≠ 0 ∧ FiniteDimensional K P.W ∧ finrank K (P.spinorNullSpace s) = finrank K P.W

/-- Defining formula for `TauCeti.SpinPolarizationData.IsPureSpinor`. -/
theorem isPureSpinor_def (s : ExteriorAlgebra K P.W) :
    P.IsPureSpinor s =
      (s ≠ 0 ∧ FiniteDimensional K P.W ∧ finrank K (P.spinorNullSpace s) = finrank K P.W) :=
  (rfl)

/-- Unpacks `TauCeti.SpinPolarizationData.IsPureSpinor` as nonzeroness, finite-dimensionality of
`P.W`, and maximal null-space dimension `finrank K (P.spinorNullSpace s) = finrank K P.W`. -/
@[grind =]
theorem isPureSpinor_iff {s : ExteriorAlgebra K P.W} :
    P.IsPureSpinor s ↔
      s ≠ 0 ∧ FiniteDimensional K P.W ∧ finrank K (P.spinorNullSpace s) = finrank K P.W :=
  Iff.rfl

/-- Every pure spinor is nonzero. -/
theorem IsPureSpinor.ne_zero {P : SpinPolarizationData Q} {s : ExteriorAlgebra K P.W}
    (hs : P.IsPureSpinor s) : s ≠ 0 :=
  hs.1

/-- Every pure spinor lives over a finite-dimensional isotropic summand `P.W`. -/
theorem IsPureSpinor.finiteDimensional_W {P : SpinPolarizationData Q} {s : ExteriorAlgebra K P.W}
    (hs : P.IsPureSpinor s) : FiniteDimensional K P.W :=
  hs.2.1

/-- The spinor null space of a pure spinor has dimension equal to `finrank K P.W`. -/
theorem IsPureSpinor.finrank_spinorNullSpace {P : SpinPolarizationData Q}
    {s : ExteriorAlgebra K P.W} (hs : P.IsPureSpinor s) :
    finrank K (P.spinorNullSpace s) = finrank K P.W :=
  hs.2.2

/-- The spinor null space of any pure spinor is totally isotropic for `Q`. -/
theorem IsPureSpinor.isTotallyIsotropic_spinorNullSpace {P : SpinPolarizationData Q}
    {s : ExteriorAlgebra K P.W} (hs : P.IsPureSpinor s) :
    Q.IsTotallyIsotropic (P.spinorNullSpace s) :=
  P.isTotallyIsotropic_spinorNullSpace hs.ne_zero

/-- The zero spinor is never a pure spinor. -/
@[simp]
theorem not_isPureSpinor_zero : ¬ P.IsPureSpinor 0 :=
  fun h ↦ h.ne_zero rfl

/-- Negating a spinor preserves purity: `-s` is pure if and only if `s` is pure. -/
@[simp]
theorem isPureSpinor_neg_iff {s : ExteriorAlgebra K P.W} :
    P.IsPureSpinor (-s) ↔ P.IsPureSpinor s := by
  rw [isPureSpinor_iff, isPureSpinor_iff, neg_ne_zero, P.spinorNullSpace_neg]

/-- Pure spinors are closed under nonzero scalar multiplication. -/
theorem IsPureSpinor.smul {P : SpinPolarizationData Q} {a : K} (ha : a ≠ 0)
    {s : ExteriorAlgebra K P.W} (hs : P.IsPureSpinor s) : P.IsPureSpinor (a • s) :=
  ⟨smul_ne_zero ha hs.ne_zero, hs.finiteDimensional_W,
    by rw [P.spinorNullSpace_smul ha, hs.finrank_spinorNullSpace]⟩

/-- A nonzero scalar multiple `a • s` (`a ≠ 0`) is a pure spinor if and only if `s` is pure. -/
theorem isPureSpinor_smul_iff {a : K} (ha : a ≠ 0) {s : ExteriorAlgebra K P.W} :
    P.IsPureSpinor (a • s) ↔ P.IsPureSpinor s :=
  ⟨fun h ↦ by simpa [inv_smul_smul₀ ha] using h.smul (inv_ne_zero ha), fun h ↦ h.smul ha⟩

/-- **Pin invariance of pure spinors** over a field of characteristic different from `2`. -/
theorem IsPureSpinor.pinRep [NeZero (2 : K)] {P : SpinPolarizationData Q} (g : pinGroup Q)
    {s : ExteriorAlgebra K P.W} (hs : P.IsPureSpinor s) :
    P.IsPureSpinor (_root_.TauCeti.pinRep Q P g s) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero (NeZero.ne (2 : K))
  refine ⟨fun h0 ↦ hs.ne_zero ?_, hs.finiteDimensional_W, ?_⟩
  · have h := congrArg (_root_.TauCeti.pinRep Q P g⁻¹) h0
    rwa [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self, map_zero] at h
  · rw [P.spinorNullSpace_pinRep_apply g s, LinearEquiv.finrank_map_eq, hs.finrank_spinorNullSpace]

/-- Over a field with `2 ≠ 0`, `pinRep Q P g s` is pure if and only if `s` is pure. -/
theorem isPureSpinor_pinRep_iff [NeZero (2 : K)] (g : pinGroup Q) {s : ExteriorAlgebra K P.W} :
    P.IsPureSpinor (_root_.TauCeti.pinRep Q P g s) ↔ P.IsPureSpinor s :=
  ⟨fun h ↦ by
      have hg := h.pinRep g⁻¹
      rwa [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at hg,
    fun h ↦ h.pinRep g⟩

/-- **Spin invariance of pure spinors** over a field of characteristic different from `2`. -/
theorem IsPureSpinor.spinRep [NeZero (2 : K)] {P : SpinPolarizationData Q} (g : spinGroup Q)
    {s : ExteriorAlgebra K P.W} (hs : P.IsPureSpinor s) :
    P.IsPureSpinor (_root_.TauCeti.spinRep Q P g s) := by
  simpa only [_root_.TauCeti.pinRep_apply, _root_.TauCeti.spinRep_apply, coe_spinToPin_apply] using
    hs.pinRep (spinToPin Q g)

/-- Over a field with `2 ≠ 0`, `spinRep Q P g s` is pure if and only if `s` is pure. -/
theorem isPureSpinor_spinRep_iff [NeZero (2 : K)] (g : spinGroup Q) {s : ExteriorAlgebra K P.W} :
    P.IsPureSpinor (_root_.TauCeti.spinRep Q P g s) ↔ P.IsPureSpinor s := by
  simpa only [_root_.TauCeti.pinRep_apply, _root_.TauCeti.spinRep_apply, coe_spinToPin_apply] using
    P.isPureSpinor_pinRep_iff (spinToPin Q g) (s := s)

/-- **Characteristic-free dimension bound on `spinorNullSpace`**: over any field `K` (including
characteristic `2`), if `V` is finite-dimensional and `P.line = ⊥`, every nonzero spinor `s ≠ 0`
satisfies `finrank K (P.spinorNullSpace s) ≤ finrank K P.W`. -/
theorem finrank_spinorNullSpace_le_finrank_W [FiniteDimensional K V] (hline : P.line = ⊥)
    {s : ExteriorAlgebra K P.W} (hs : s ≠ 0) :
    finrank K (P.spinorNullSpace s) ≤ finrank K P.W := by
  have hnd := P.polarBilin_nondegenerate_of_line_eq_bot hline
  have hle : P.spinorNullSpace s ≤
      LinearMap.BilinForm.orthogonal Q.polarBilin (P.spinorNullSpace s) :=
    fun u hu v hv ↦ P.polar_eq_zero_of_mem_spinorNullSpace hs hv hu
  have h2 := LinearMap.BilinForm.two_mul_finrank_le_finrank_of_le_orthogonal hnd hle
  have hdim := P.finrank_eq_two_mul_finrank_W_add_finrank_line
  rw [hline, finrank_bot, add_zero] at hdim
  omega

/-- Over any field `K` with `P.W` finite-dimensional and `P.line = ⊥`, a nonzero spinor `s` is pure
if and only if `finrank K P.W ≤ finrank K (P.spinorNullSpace s)`. -/
theorem isPureSpinor_iff_finrank_le [FiniteDimensional K P.W] (hline : P.line = ⊥)
    {s : ExteriorAlgebra K P.W} (hs : s ≠ 0) :
    P.IsPureSpinor s ↔ finrank K P.W ≤ finrank K (P.spinorNullSpace s) := by
  have : FiniteDimensional K V := P.finiteDimensional_V_of_W
  exact ⟨fun h ↦ h.finrank_spinorNullSpace.ge,
    fun hge ↦ ⟨hs, inferInstance,
      le_antisymm (P.finrank_spinorNullSpace_le_finrank_W hline hs) hge⟩⟩

end FieldPureSpinor


/-! ### 2. Monomial Pure Spinors in Even Polarizations -/

section MonomialPureSpinors

private lemma homogeneous_wedge_add_contract_eq_zero_iff {K V ι : Type*} [CommRing K]
    [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
    [LinearOrder ι] (b : Module.Basis ι K P.W) (T : Finset ι) (x : P.W) (y : P.W') :
    P.wedge x (b.ExteriorAlgebra T) + P.contract y (b.ExteriorAlgebra T) = 0 ↔
      P.wedge x (b.ExteriorAlgebra T) = 0 ∧ P.contract y (b.ExteriorAlgebra T) = 0 := by
  refine ⟨fun hsum ↦ ?_, fun ⟨hx, hy⟩ ↦ by rw [hx, hy, add_zero]⟩
  have hmem : b.ExteriorAlgebra T ∈ ⋀[K]^T.card P.W := by
    have h := (b.exteriorPower T.card (⟨T, rfl⟩ : Set.powersetCard ι T.card)).2
    rwa [← _root_.ExteriorAlgebra.basis_eq_coe_basis] at h
  have hwedge : P.wedge x (b.ExteriorAlgebra T) ∈ ⋀[K]^(T.card + 1) P.W := by
    rw [P.wedge_apply]
    exact TauCeti.ExteriorAlgebra.ι_mul_mem_exteriorPower x hmem
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · rw [h0] at hmem
    have hy0 : P.contract y (b.ExteriorAlgebra T) = 0 := by
      rw [P.contract_apply]
      exact TauCeti.ExteriorAlgebra.contractLeft_eq_zero_of_mem_exteriorPower_zero _ hmem
    rw [hy0, add_zero] at hsum
    exact ⟨hsum, hy0⟩
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [hk] at hmem hwedge
    have hcontract : P.contract y (b.ExteriorAlgebra T) ∈ ⋀[K]^k P.W := by
      rw [P.contract_apply]
      exact TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower _ hmem
    have hdisj : Disjoint (⋀[K]^(k + 1 + 1) P.W) (⋀[K]^k P.W) :=
      DirectSum.Decomposition.isInternal (fun n ↦ ⋀[K]^n P.W) |>.submodule_iSupIndep (k + 2)
        |>.mono_right (le_iSup₂_of_le k (by omega) le_rfl)
    have hx0 : P.wedge x (b.ExteriorAlgebra T) = 0 := by
      have heq := eq_neg_of_add_eq_zero_left hsum
      exact Submodule.disjoint_def.mp hdisj _ hwedge (heq ▸ neg_mem hcontract)
    rw [hx0, zero_add] at hsum
    exact ⟨hx0, hsum⟩

private lemma contract_exteriorAlgebra_eq_zero_iff {K V ι : Type*} [CommRing K]
    [AddCommGroup V] [Module K V] {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
    [Fintype ι] [LinearOrder ι] (b : Module.Basis ι K P.W) (T : Finset ι) (y : P.W') :
    P.contract y (b.ExteriorAlgebra T) = 0 ↔
      y ∈ Submodule.span K (P.dualBasis b '' ((Tᶜ : Finset ι) : Set ι)) := by
  classical
  have hy_eq : P.pairingEquiv y = ∑ j : ι, (P.dualBasis b).repr y j • b.coord j := by
    conv_lhs => rw [← (P.dualBasis b).sum_repr y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, P.dualBasis_apply, P.pairingEquiv_dualVector]
  have hact : P.contract y (b.ExteriorAlgebra T) =
      ∑ j ∈ T, ((P.dualBasis b).repr y j •
        (TauCeti.ExteriorAlgebra.basisEraseSign j T • b.ExteriorAlgebra (T.erase j))) := by
    rw [P.contract_apply, hy_eq, map_sum, LinearMap.sum_apply]
    simp only [map_smul, LinearMap.smul_apply, TauCeti.ExteriorAlgebra.contractLeft_coord_basis,
      smul_ite, smul_zero, ← Finset.sum_filter, Finset.filter_univ_mem]
  rw [(P.dualBasis b).mem_span_image]
  constructor
  · intro h0 j hj
    by_contra hjc
    have hjT : j ∈ T := Finset.notMem_compl.mp hjc
    have hcoord := congrArg (b.ExteriorAlgebra.coord (T.erase j)) hact
    rw [h0, map_zero, map_sum] at hcoord
    rw [Finset.sum_eq_single j] at hcoord
    · rcases Int.units_eq_one_or (TauCeti.ExteriorAlgebra.basisEraseSign j T) with hs | hs
      · rw [hs, one_smul, map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_eq_same, smul_eq_mul, mul_one] at hcoord
        exact (Finsupp.mem_support_iff.mp hj) hcoord.symm
      · rw [hs, Units.neg_smul, one_smul, map_smul, map_neg, Module.Basis.coord_apply,
          Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_neg_one] at hcoord
        exact (Finsupp.mem_support_iff.mp hj) (neg_eq_zero.mp hcoord.symm)
    · intro k _ hkj
      have hne : T.erase k ≠ T.erase j := fun heq ↦ hkj <| by
        have hk' : j ∈ T.erase k := Finset.mem_erase.mpr ⟨hkj.symm, hjT⟩
        rw [heq] at hk'
        exact (Finset.notMem_erase j T hk').elim
      simp [Module.Basis.coord_apply, hne.symm]
    · intro hnot; exact (hnot hjT).elim
  · intro hspan
    rw [hact]
    refine Finset.sum_eq_zero fun j hjT ↦ ?_
    have hj0 : (P.dualBasis b).repr y j = 0 := by
      by_contra hne
      have hjc : j ∈ ((Tᶜ : Finset ι) : Set ι) := hspan (Finsupp.mem_support_iff.mpr hne)
      exact (Finset.mem_compl.mp hjc) hjT
    rw [hj0, zero_smul]

/-- For an even polarization (`P.line = ⊥`) over any commutative ring `K`, the vacuum spinor
`1 : ExteriorAlgebra K P.W` has spinor null space equal to `P.W'`. -/
@[simp]
theorem spinorNullSpace_one {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (P : SpinPolarizationData Q) (hline : P.line = ⊥) :
    P.spinorNullSpace (1 : ExteriorAlgebra K P.W) = P.W' := by
  ext v
  obtain ⟨⟨⟨x, y⟩, z⟩, rfl⟩ := P.decompositionEquiv.surjective v
  have hz : (z : V) = 0 := Submodule.mem_bot K |>.mp (hline ▸ z.2)
  rw [P.decompositionEquiv_apply, hz, add_zero, mem_spinorNullSpace_iff, map_add, map_add,
    LinearMap.add_apply, spinAction_ι, spinAction_ι, P.cliffordOperator_coe_W,
    P.cliffordOperator_coe_W', P.wedge_apply, mul_one, P.contract_apply,
    show (1 : ExteriorAlgebra K P.W) = algebraMap K (ExteriorAlgebra K P.W) 1 from
      (map_one _).symm,
    contractLeft_algebraMap, add_zero, ExteriorAlgebra.ι_eq_zero_iff]
  refine ⟨fun hx ↦ by rw [hx, Submodule.coe_zero, zero_add]; exact y.2, fun hmem ↦ ?_⟩
  have hsymm : P.decompositionEquiv.symm (((0 : P.W) : V) + (⟨(x : V) + y, hmem⟩ : P.W') +
      ((0 : P.line) : V)) = P.decompositionEquiv.symm ((x : V) + y + ((0 : P.line) : V)) := by
    simp
  rw [P.decompositionEquiv_symm_apply, P.decompositionEquiv_symm_apply] at hsymm
  exact (congrArg (Prod.fst ∘ Prod.fst) hsymm).symm

section CommRingMonomial

variable {K V ι : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
  [Fintype ι] [LinearOrder ι] (b : Module.Basis ι K P.W)

/-- **Coordinate characterization of `spinorNullSpace` on an exterior basis monomial**: over any
commutative ring `K`, `(x : V) + (y : V)` (`x : P.W`, `y : P.W'`) annihilates `b.ExteriorAlgebra T`
if and only if `x ∈ span_K (b '' T)` and `y ∈ span_K (P.dualBasis b '' Tᶜ)`. -/
theorem mem_spinorNullSpace_exteriorAlgebra_iff (T : Finset ι) (x : P.W) (y : P.W') :
    ((x : V) + (y : V)) ∈ P.spinorNullSpace (b.ExteriorAlgebra T) ↔
      x ∈ Submodule.span K (b '' (T : Set ι)) ∧
        y ∈ Submodule.span K (P.dualBasis b '' ((Tᶜ : Finset ι) : Set ι)) := by
  rw [mem_spinorNullSpace_iff, map_add, map_add, LinearMap.add_apply, spinAction_ι, spinAction_ι,
    P.cliffordOperator_coe_W, P.cliffordOperator_coe_W',
    homogeneous_wedge_add_contract_eq_zero_iff, P.wedge_apply, b.ι_mul_exteriorAlgebra_eq_zero_iff,
    contract_exteriorAlgebra_eq_zero_iff]

/-- **Explicit decomposition of `spinorNullSpace (b.ExteriorAlgebra T)`** when `P.line = ⊥` over
any commutative ring `K`: it is the internal direct sum of `span_K {b i : i ∈ T}` in `P.W` and
`span_K {P.dualBasis b j : j ∈ Tᶜ}` in `P.W'`. -/
theorem spinorNullSpace_exteriorAlgebra (hline : P.line = ⊥) (T : Finset ι) :
    P.spinorNullSpace (b.ExteriorAlgebra T) =
      (Submodule.span K (b '' (T : Set ι))).map P.W.subtype ⊔
        (Submodule.span K (P.dualBasis b '' ((Tᶜ : Finset ι) : Set ι))).map P.W'.subtype := by
  ext v
  obtain ⟨⟨⟨x, y⟩, z⟩, rfl⟩ := P.decompositionEquiv.surjective v
  have hz : (z : V) = 0 := Submodule.mem_bot K |>.mp (hline ▸ z.2)
  rw [P.decompositionEquiv_apply, hz, add_zero, P.mem_spinorNullSpace_exteriorAlgebra_iff b T x y]
  refine ⟨fun ⟨hx, hy⟩ ↦ Submodule.mem_sup.mpr ⟨x, ⟨x, hx, rfl⟩, y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
  rintro hsup
  obtain ⟨u, ⟨x', hx', rfl⟩, w, ⟨y', hy', rfl⟩, heq⟩ := Submodule.mem_sup.mp hsup
  have hval : (x' : V) + (y' : V) + ((0 : P.line) : V) =
      (x : V) + (y : V) + ((0 : P.line) : V) := by
    simpa only [Submodule.coe_subtype, Submodule.coe_zero, add_zero] using heq
  have hsymm := congrArg P.decompositionEquiv.symm hval
  rw [P.decompositionEquiv_symm_apply, P.decompositionEquiv_symm_apply] at hsymm
  have hxy := congrArg Prod.fst hsymm
  have hx_eq : x' = x := congrArg Prod.fst hxy
  have hy_eq : y' = y := congrArg Prod.snd hxy
  exact ⟨hx_eq ▸ hx', hy_eq ▸ hy'⟩

/-- For an even polarization (`P.line = ⊥`), the top exterior basis monomial
`b.ExteriorAlgebra Finset.univ` has spinor null space equal to `P.W`. -/
@[simp]
theorem spinorNullSpace_exteriorAlgebra_univ (hline : P.line = ⊥) :
    P.spinorNullSpace (b.ExteriorAlgebra Finset.univ) = P.W := by
  rw [P.spinorNullSpace_exteriorAlgebra b hline Finset.univ]
  have htop : Submodule.span K (b '' ((Finset.univ : Finset ι) : Set ι)) = ⊤ := by
    rw [Finset.coe_univ, Set.image_univ, b.span_eq]
  have hbot : Submodule.span K (P.dualBasis b '' (((Finset.univ : Finset ι)ᶜ : Finset ι) : Set ι)) =
      ⊥ := by simp
  rw [htop, hbot, Submodule.map_bot, sup_bot_eq, Submodule.map_top, Submodule.range_subtype]

end CommRingMonomial

/-- Over any commutative ring `K` with `P.line = ⊥`, intersecting `P.spinorNullSpace
(b.ExteriorAlgebra T)` with `P.W` recovers `span_K {b i : i ∈ T}`. -/
theorem spinorNullSpace_exteriorAlgebra_inf_W {K V ι : Type*} [CommRing K] [AddCommGroup V]
    [Module K V] {Q : QuadraticForm K V} (P : SpinPolarizationData Q) [Finite ι] [LinearOrder ι]
    (b : Module.Basis ι K P.W) (hline : P.line = ⊥) (T : Finset ι) :
    P.spinorNullSpace (b.ExteriorAlgebra T) ⊓ P.W =
      (Submodule.span K (b '' (T : Set ι))).map P.W.subtype := by
  cases nonempty_fintype ι
  ext v
  refine ⟨fun ⟨hv, hvW⟩ ↦ ?_, fun h ↦ ?_⟩
  · let x : P.W := ⟨v, hvW⟩
    have hv' : ((x : V) + ((0 : P.W') : V)) ∈ P.spinorNullSpace (b.ExteriorAlgebra T) := by
      simpa [x] using hv
    exact ⟨x, (P.mem_spinorNullSpace_exteriorAlgebra_iff b T x 0).mp hv' |>.1, rfl⟩
  · obtain ⟨x, hx, rfl⟩ := h
    rw [P.spinorNullSpace_exteriorAlgebra b hline T]
    exact ⟨Submodule.mem_sup_left ⟨x, hx, rfl⟩, x.2⟩

private lemma finrank_span_basis_image {K M ι : Type*} [Field K] [AddCommGroup M] [Module K M]
    (bM : Module.Basis ι K M) (S : Finset ι) :
    finrank K ↥(Submodule.span K (bM '' (S : Set ι))) = S.card := by
  have hrw : bM '' (S : Set ι) = Set.range (bM ∘ (Subtype.val : S → ι)) := by ext; simp
  rw [hrw, finrank_span_eq_card (bM.linearIndependent.comp _ Subtype.val_injective),
    Fintype.card_coe]

section FieldMonomial

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
  [Finite ι] [LinearOrder ι] (b : Module.Basis ι K P.W)

private lemma disjoint_W_W' : Disjoint P.W P.W' := by
  rw [Submodule.disjoint_def]
  intro v hvW hvW'
  have hsymm : P.decompositionEquiv.symm (((⟨v, hvW⟩ : P.W) : V) + ((0 : P.W') : V) +
      ((0 : P.line) : V)) =
      P.decompositionEquiv.symm (((0 : P.W) : V) + ((⟨v, hvW'⟩ : P.W') : V) +
      ((0 : P.line) : V)) := by simp
  rw [P.decompositionEquiv_symm_apply, P.decompositionEquiv_symm_apply] at hsymm
  exact congrArg Subtype.val (congrArg (Prod.fst ∘ Prod.fst) hsymm)

/-- **Every exterior basis monomial `b.ExteriorAlgebra T` is a pure spinor** for an even
polarization (`P.line = ⊥`) over any field `K`. -/
theorem isPureSpinor_exteriorAlgebra (hline : P.line = ⊥) (T : Finset ι) :
    P.IsPureSpinor (b.ExteriorAlgebra T) := by
  cases nonempty_fintype ι
  have hfdW : FiniteDimensional K P.W := .of_basis b
  have : FiniteDimensional K V := P.finiteDimensional_V_of_W
  refine ⟨b.ExteriorAlgebra.ne_zero T, hfdW, ?_⟩
  let UT := (Submodule.span K (b '' (T : Set ι))).map P.W.subtype
  let UT' := (Submodule.span K (P.dualBasis b '' ((Tᶜ : Finset ι) : Set ι))).map P.W'.subtype
  have hdisj : Disjoint UT UT' :=
    (P.disjoint_W_W').mono (Submodule.map_subtype_le P.W _) (Submodule.map_subtype_le P.W' _)
  have h1 : finrank K UT = T.card := by
    rw [Submodule.finrank_map_subtype_eq P.W _, finrank_span_basis_image b T]
  have h2 : finrank K UT' = (Tᶜ : Finset ι).card := by
    rw [Submodule.finrank_map_subtype_eq P.W' _, finrank_span_basis_image (P.dualBasis b) Tᶜ]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq UT UT'
  rw [hdisj.eq_bot, finrank_bot, add_zero, h1, h2, Finset.card_compl,
    Nat.add_sub_of_le (Finset.card_le_univ T)] at hsup
  rw [P.spinorNullSpace_exteriorAlgebra b hline T, hsup, finrank_eq_card_basis b]

/-- Over a field `K` with `P.line = ⊥`, the intersection of `P.spinorNullSpace
(b.ExteriorAlgebra T)` with `P.W` has dimension `T.card`. -/
theorem finrank_spinorNullSpace_exteriorAlgebra_inf_W (hline : P.line = ⊥) (T : Finset ι) :
    finrank K ↥(P.spinorNullSpace (b.ExteriorAlgebra T) ⊓ P.W) = T.card := by
  have : FiniteDimensional K P.W := .of_basis b
  rw [P.spinorNullSpace_exteriorAlgebra_inf_W b hline T,
    Submodule.finrank_map_subtype_eq P.W _, finrank_span_basis_image b T]

end FieldMonomial

/-- For an even polarization (`P.line = ⊥`) over a field `K` with `P.W` finite-dimensional, the
vacuum spinor `1` is a pure spinor. -/
theorem isPureSpinor_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {Q : QuadraticForm K V} (P : SpinPolarizationData Q) [FiniteDimensional K P.W]
    (hline : P.line = ⊥) : P.IsPureSpinor (1 : ExteriorAlgebra K P.W) := by
  refine ⟨one_ne_zero, inferInstance, ?_⟩
  rw [P.spinorNullSpace_one hline, P.finrank_W'_eq_finrank_W]

end MonomialPureSpinors

/-! ### 3. Cartan Hyperbolic-Pair Orthogonality and Chevalley Self-Isotropy -/

section CartanOrthogonality

section CommRingCartan

variable {K V ι : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
  [Fintype ι] [LinearOrder ι] (b : Module.Basis ι K P.W)

/-- **Cartan hyperbolic-pair orthogonality for `chevalleyRevForm`**: if `P.line = ⊥` and
`v ∈ P.spinorNullSpace s ⊓ P.spinorNullSpace t` admits `u : V` with `QuadraticMap.polar Q v u = 1`,
then `P.chevalleyRevForm b s t = 0`. -/
theorem chevalleyRevForm_eq_zero_of_mem_spinorNullSpace (hline : P.line = ⊥)
    {s t : ExteriorAlgebra K P.W} {v u : V}
    (hvs : v ∈ P.spinorNullSpace s) (hvt : v ∈ P.spinorNullSpace t)
    (huv : QuadraticMap.polar Q v u = 1) :
    P.chevalleyRevForm b s t = 0 := by
  have ht : t = spinAction Q P (CliffordAlgebra.ι Q v)
      (spinAction Q P (CliffordAlgebra.ι Q u) t) := by
    have hrel := ι_mul_ι_add_swap (Q := Q) v u
    have hact := LinearMap.congr_fun (congrArg (spinAction Q P) hrel) t
    rw [map_add, LinearMap.add_apply, map_mul, mul_apply_eq_comp, map_mul, mul_apply_eq_comp,
      (P.mem_spinorNullSpace_iff).mp hvt, map_zero, add_zero, huv, map_one, map_one,
      one_apply_eq_self] at hact
    exact hact.symm
  conv_lhs => rw [ht]
  have htr := P.chevalleyRevForm_spinAction_left_of_line_eq_bot b hline (CliffordAlgebra.ι Q v) s
    (spinAction Q P (CliffordAlgebra.ι Q u) t)
  rw [reverse_ι] at htr
  rw [← htr, (P.mem_spinorNullSpace_iff).mp hvs, map_zero, LinearMap.zero_apply]

/-- **Cartan hyperbolic-pair orthogonality for `chevalleyStarForm`**: if `P.line = ⊥` and
`v ∈ P.spinorNullSpace s ⊓ P.spinorNullSpace t` admits `u : V` with `QuadraticMap.polar Q v u = 1`,
then `P.chevalleyStarForm b s t = 0`. -/
theorem chevalleyStarForm_eq_zero_of_mem_spinorNullSpace (hline : P.line = ⊥)
    {s t : ExteriorAlgebra K P.W} {v u : V}
    (hvs : v ∈ P.spinorNullSpace s) (hvt : v ∈ P.spinorNullSpace t)
    (huv : QuadraticMap.polar Q v u = 1) :
    P.chevalleyStarForm b s t = 0 := by
  rw [P.chevalleyStarForm_eq_chevalleyRevForm_involute]
  refine P.chevalleyRevForm_eq_zero_of_mem_spinorNullSpace b hline ?_ hvt huv
  rw [mem_spinorNullSpace_iff]
  obtain ⟨⟨⟨x, y⟩, z⟩, hxyz⟩ := P.decompositionEquiv.surjective v
  have hz : (z : V) = 0 := Submodule.mem_bot K |>.mp (hline ▸ z.2)
  have hv_eq : v = (x : V) + (y : V) := by
    rw [← hxyz, P.decompositionEquiv_apply, hz, add_zero]
  have hanti : spinAction Q P (CliffordAlgebra.ι Q v) (involute s) =
      -involute (spinAction Q P (CliffordAlgebra.ι Q v) s) := by
    rw [hv_eq, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      spinAction_ι, spinAction_ι, P.cliffordOperator_coe_W, P.cliffordOperator_coe_W',
      P.wedge_apply, P.wedge_apply, P.contract_apply, P.contract_apply]
    change CliffordAlgebra.ι _ x * involute s + contractLeft (P.pairingEquiv y) (involute s) =
      -involute (CliffordAlgebra.ι _ x * s + contractLeft (P.pairingEquiv y) s)
    rw [map_add, map_mul, involute_ι, neg_mul, involute_contractLeft]
    abel
  rw [hanti, (P.mem_spinorNullSpace_iff).mp hvs, map_zero, neg_zero]

end CommRingCartan

section FieldCartan

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  {Q : QuadraticForm K V} (P : SpinPolarizationData Q)
  [Fintype ι] [LinearOrder ι] (b : Module.Basis ι K P.W)

/-- Over any field `K` with `P.line = ⊥`, if `P.spinorNullSpace s ≠ ⊥`, then `s` is self-isotropic
for `P.chevalleyRevForm b`. -/
theorem chevalleyRevForm_self_eq_zero_of_spinorNullSpace_ne_bot (hline : P.line = ⊥)
    {s : ExteriorAlgebra K P.W} (hns : P.spinorNullSpace s ≠ ⊥) :
    P.chevalleyRevForm b s s = 0 := by
  obtain ⟨v, hv, hv0⟩ := (P.spinorNullSpace s).exists_mem_ne_zero_of_ne_bot hns
  have hnd := P.polarBilin_nondegenerate_of_line_eq_bot hline
  have hex : ∃ u : V, QuadraticMap.polar Q v u ≠ 0 := by
    by_contra! hall
    exact hv0 (hnd.1 v hall)
  obtain ⟨u, hu⟩ := hex
  exact P.chevalleyRevForm_eq_zero_of_mem_spinorNullSpace b hline hv hv
    (v := v) (u := (QuadraticMap.polar Q v u)⁻¹ • u)
    (by rw [QuadraticMap.polar_smul_right, smul_eq_mul, inv_mul_cancel₀ hu])

/-- Over any field `K` with `P.line = ⊥`, if `P.spinorNullSpace s ≠ ⊥`, then `s` is self-isotropic
for `P.chevalleyStarForm b`. -/
theorem chevalleyStarForm_self_eq_zero_of_spinorNullSpace_ne_bot (hline : P.line = ⊥)
    {s : ExteriorAlgebra K P.W} (hns : P.spinorNullSpace s ≠ ⊥) :
    P.chevalleyStarForm b s s = 0 := by
  obtain ⟨v, hv, hv0⟩ := (P.spinorNullSpace s).exists_mem_ne_zero_of_ne_bot hns
  have hnd := P.polarBilin_nondegenerate_of_line_eq_bot hline
  have hex : ∃ u : V, QuadraticMap.polar Q v u ≠ 0 := by
    by_contra! hall
    exact hv0 (hnd.1 v hall)
  obtain ⟨u, hu⟩ := hex
  exact P.chevalleyStarForm_eq_zero_of_mem_spinorNullSpace b hline hv hv
    (v := v) (u := (QuadraticMap.polar Q v u)⁻¹ • u)
    (by rw [QuadraticMap.polar_smul_right, smul_eq_mul, inv_mul_cancel₀ hu])

/-- **Pure spinors are Chevalley-isotropic in positive rank (`chevalleyRevForm`)**: over any field
`K` with `P.line = ⊥` and `[Nonempty ι]`, every pure spinor `s` satisfies
`P.chevalleyRevForm b s s = 0`. -/
theorem IsPureSpinor.chevalleyRevForm_self_eq_zero [Nonempty ι] {P : SpinPolarizationData Q}
    (b : Module.Basis ι K P.W) (hline : P.line = ⊥) {s : ExteriorAlgebra K P.W}
    (hs : P.IsPureSpinor s) : P.chevalleyRevForm b s s = 0 := by
  have : FiniteDimensional K P.W := .of_basis b
  refine P.chevalleyRevForm_self_eq_zero_of_spinorNullSpace_ne_bot b hline fun hbot ↦ ?_
  have hfin := hs.finrank_spinorNullSpace
  rw [hbot, finrank_bot, finrank_eq_card_basis b] at hfin
  exact Fintype.card_ne_zero hfin.symm

/-- **Pure spinors are Chevalley-isotropic in positive rank (`chevalleyStarForm`)**: over any field
`K` with `P.line = ⊥` and `[Nonempty ι]`, every pure spinor `s` satisfies
`P.chevalleyStarForm b s s = 0`. -/
theorem IsPureSpinor.chevalleyStarForm_self_eq_zero [Nonempty ι] {P : SpinPolarizationData Q}
    (b : Module.Basis ι K P.W) (hline : P.line = ⊥) {s : ExteriorAlgebra K P.W}
    (hs : P.IsPureSpinor s) : P.chevalleyStarForm b s s = 0 := by
  have : FiniteDimensional K P.W := .of_basis b
  refine P.chevalleyStarForm_self_eq_zero_of_spinorNullSpace_ne_bot b hline fun hbot ↦ ?_
  have hfin := hs.finrank_spinorNullSpace
  rw [hbot, finrank_bot, finrank_eq_card_basis b] at hfin
  exact Fintype.card_ne_zero hfin.symm

end FieldCartan

end CartanOrthogonality

/-! ### 4. Concrete Non-Vacuity Witness -/

section Witnesses

/-- Concrete rank-two (`Spin(4)`) witness over `ℚ` on `splitEvenPolarization ℚ 2` exhibiting
monomial pure spinors of both chiralities, exact null spaces `W'` and `W`, Chevalley self-isotropy,
and non-purity of `0`. -/
theorem splitEvenPolarization_two_monomial_pure_witness :
    let P := splitEvenPolarization ℚ 2
    let b := splitEvenBasis ℚ 2
    P.IsPureSpinor (1 : ExteriorAlgebra ℚ P.W) ∧
      P.IsPureSpinor (b.ExteriorAlgebra {0}) ∧
      ¬ P.IsPureSpinor (0 : ExteriorAlgebra ℚ P.W) ∧
      P.spinorNullSpace (1 : ExteriorAlgebra ℚ P.W) = P.W' ∧
      P.spinorNullSpace (b.ExteriorAlgebra Finset.univ) = P.W ∧
      P.chevalleyRevForm b 1 1 = 0 ∧
      P.chevalleyStarForm b (b.ExteriorAlgebra {0}) (b.ExteriorAlgebra {0}) = 0 := by
  let P := splitEvenPolarization ℚ 2
  let b := splitEvenBasis ℚ 2
  have hline : P.line = ⊥ := splitEvenPolarization_line ℚ 2
  have hp1 : P.IsPureSpinor (1 : ExteriorAlgebra ℚ P.W) := P.isPureSpinor_one hline
  have hp0 : P.IsPureSpinor (b.ExteriorAlgebra {0}) := P.isPureSpinor_exteriorAlgebra b hline {0}
  exact ⟨hp1, hp0, P.not_isPureSpinor_zero, P.spinorNullSpace_one hline,
    P.spinorNullSpace_exteriorAlgebra_univ b hline,
    hp1.chevalleyRevForm_self_eq_zero b hline, hp0.chevalleyStarForm_self_eq_zero b hline⟩

end Witnesses

end TauCeti.SpinPolarizationData
