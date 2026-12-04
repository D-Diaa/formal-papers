module

public import PaperLib.AlgebraicTopology.Spectra.Stable.EquivariantSphereSpectrum
public import PaperLib.AlgebraicTopology.Spectra.Stable.GenuineOmegaSpectrum
public import PaperLib.AlgebraicTopology.Equivariant.MackeyAbelian

import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
import Mathlib.CategoryTheory.Triangulated.TStructure.TExact

/-!
# Hill–Hopkins–Ravenel Equivariant Norm Functor, Regular Slice Filtration, and Kervaire Stems

This module develops the Hill–Hopkins–Ravenel genuine equivariant slice-norm framework and its
256-periodic gap detection mechanism under standard Lean axioms:

1. **Regular slice cell dimensions and index-scaling arithmetic** (`regularSliceCellDim`,
   `hhrRegularSliceDim_mul_relIndex`, `sliceConnectivity_mul_relIndex`, `kervaireStem`): regular
   slice cells $G_+ \wedge_H S^{k\rho_H - \varepsilon}$ ($\varepsilon \in \{0, 1\}$) of dimension
   $k |H| - \varepsilon$, multiplication of regular slice connectivity $(> m - 1)$ by $[H : K]$
   under indexed-smash norm functors $N_K^H$, and the $2$-adic congruence
   $2^{j+1} - 2 \equiv 254 \equiv -2 \pmod{256}$ for $j \ge 7$.
2. **Genuine equivariant slice-norm filtration carrier** (`EquivariantSliceNorm`,
   `c2NontrivialSliceNorm`): packages subgroup-indexed pretriangulated equivariant stable categories
   $\mathrm{Sp}^H$, antitone regular slice filtrations $\tau_{\ge n}^H$ with Bousfield slice
   localizations $P^n$, restriction and Hill–Hopkins–Ravenel norm functors $N_K^H$ (with identity
   and composition natural isomorphisms, restriction commuting with $P^n$, and killing negative
   slice truncations of $(-1)$-connected spectra via `isZero_res_neg_sliceLoc_of_connective`),
   geometric fixed-point functors $\Phi^H$ satisfying $\Phi^H \circ N_K^H \cong \Phi^K$, and
   $0$-slice Eilenberg–MacLane functors with $\underline{\pi}_0(H M) \cong M$ and
   $P_0^0 X \cong H\underline{\pi}_0(X)$, together with a concrete non-degenerate $C_2$ model
   realizing both nontrivial $0$-slices on `DerivedCategory (MackeyFunctor ℤ H)` and a norm
   sending a nonzero $1$-slice in $\mathrm{Sp}^e$ to a nonzero $2$-slice in $\mathrm{Sp}^{C_2}$.
3. **General $P$-periodic graded shifts, $256$-periodic gap vanishing, and sharpness witnesses**
   (`periodicShiftNatEquiv`, `periodicShiftEquiv`, `kervaireStem_graded_eq_zero`,
   `periodicMod256ZeroSubgroup`, `periodicMod256Counterexample_at_six`): proves $P$-periodic shift
   equivalences $B_{k + Pm} \simeq B_k$ for any period $P \in \mathbb{Z}$, specializes to
   $P = 256$ with gap vanishing $B_{-2} = 0$ to kill every Kervaire stem $B_{2^{j+1}-2}$ for
   $j \ge 7$, instantiated concretely by `periodicMod256ZeroSubgroup` and contrasted with
   `periodicMod256Counterexample_at_six` at dimension $126$.
4. **Genuine $C_8$-equivariant orthogonal $\Omega$-spectrum gap detection**
   (`subsingleton_neg_two_of_isGenuineOmegaSpectrum`, `fixedDetectHom`,
   `kervaireStem_fixed_eq_zero_of_isGenuineOmegaSpectrum`,
   `kervaire_vanishing_of_genuineOmegaSpectrum`,
   `kervaire_dimension_dichotomy_of_genuineOmegaSpectrum`, `hhr_slice_norm_gap_consequence`):
   derives $\pi_{-2}^{C_8}(\Omega) = 0$ from `IsGenuineOmegaSpectrum` and geometric level-$4$ gap
   vanishing $\pi_2((\Omega_4)^{C_8}) = 0$, proves Kervaire vanishing for $j \ge 7$ and the
   dimension dichotomy $\{2, 6, 14, 30, 62, 126\}$ under $256$-periodicity and detection, and
   instantiates the gap hypothesis unconditionally via `contractibleRepSpectrum`.

## Main definitions

- `PaperLib.AlgebraicTopology.Equivariant.regularSliceCellDim`
- `PaperLib.AlgebraicTopology.Equivariant.kervaireStem`
- `PaperLib.AlgebraicTopology.Equivariant.EquivariantSliceNorm`
- `PaperLib.AlgebraicTopology.Equivariant.c2NontrivialSliceNorm`
- `PaperLib.AlgebraicTopology.Equivariant.periodicShiftNatEquiv`
- `PaperLib.AlgebraicTopology.Equivariant.periodicShiftEquiv`
- `PaperLib.AlgebraicTopology.Equivariant.periodicMod256ZeroSubgroup`
- `PaperLib.AlgebraicTopology.Equivariant.periodicMod256Subgroup`
- `PaperLib.AlgebraicTopology.Equivariant.fixedMapOfHom`
- `PaperLib.AlgebraicTopology.Equivariant.fixedDetectHom`

## Main results

- `PaperLib.AlgebraicTopology.Equivariant.hhrRegularSliceDim_mul_relIndex`
- `PaperLib.AlgebraicTopology.Equivariant.sliceConnectivity_mul_relIndex`
- `EquivariantSliceNorm.isZero_neg_sliceLoc_of_connective`
- `EquivariantSliceNorm.isZero_res_neg_sliceLoc_of_connective`
- `PaperLib.AlgebraicTopology.Equivariant.c2NontrivialSliceNorm_norm_nondeg`
- `PaperLib.AlgebraicTopology.Equivariant.kervaireStem_graded_eq_zero`
- `PaperLib.AlgebraicTopology.Equivariant.periodicMod256Counterexample_at_six`
- `PaperLib.AlgebraicTopology.Equivariant.subsingleton_neg_two_of_isGenuineOmegaSpectrum`
- `PaperLib.AlgebraicTopology.Equivariant.kervaireStem_fixed_eq_zero_of_isGenuineOmegaSpectrum`
- `PaperLib.AlgebraicTopology.Equivariant.kervaire_vanishing_of_genuineOmegaSpectrum`
- `PaperLib.AlgebraicTopology.Equivariant.kervaire_dimension_dichotomy_of_genuineOmegaSpectrum`
- `PaperLib.AlgebraicTopology.Equivariant.hhr_slice_norm_gap_consequence`
- `PaperLib.AlgebraicTopology.Equivariant.subsingleton_piTwo_level4_contractibleRep_zmod8SignRep`

## Implementation notes

The construction of the Hill–Hopkins–Ravenel detection spectrum
$\Omega = (D^{-1}\mathrm{MU}^{((C_8))})^{C_8}$, its $256$-periodicity equivalence, and the framed
Kervaire–Arf homomorphism on $\pi_{2^{j+1}-2}(\mathbb{S})$ are parameterized explicitly here; full
instantiation awaits formalization of normed real bordism and Pontryagin–Thom carriers.

## References

- M. A. Hill, M. J. Hopkins, and D. C. Ravenel (2016), *On the nonexistence of elements of Kervaire
  invariant one*, Ann. of Math. (2) 184, no. 1, 1–262.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.Pretriangulated
open _root_.AlgebraicTopology (MackeyFunctor)
open scoped ZeroObject Topology

namespace PaperLib.AlgebraicTopology.Equivariant

universe u v w u₀ v₀ w₁ wₘ

/-! ### 1. Regular Slice Cell Dimensions, Index Scaling, and Kervaire Stems -/

section SliceDimensions

variable {G : Type u} [Group G]

/-- Dimension $k |H| - \varepsilon \in \mathbb{Z}$ of the Hill–Hopkins–Ravenel slice cell
$G_+ \wedge_H S^{k \rho_H - \varepsilon}$ ($\varepsilon \in \{0, 1\}$, $\rho_H$ the regular
representation of $H \le G$). -/
def regularSliceCellDim (H : Subgroup G) (k : ℤ) (ε : Fin 2) : ℤ :=
  PaperLib.AlgebraicTopology.hhrRegularSliceDim H k - (ε : ℤ)

/-- Unfolding formula for `regularSliceCellDim`. -/
theorem regularSliceCellDim_def (H : Subgroup G) (k : ℤ) (ε : Fin 2) :
    regularSliceCellDim H k ε = k * (Nat.card H : ℤ) - (ε : ℤ) := by
  rw [regularSliceCellDim, PaperLib.AlgebraicTopology.hhrRegularSliceDim_def]

@[simp, grind =] theorem regularSliceCellDim_zero (H : Subgroup G) (k : ℤ) :
    regularSliceCellDim H k 0 = PaperLib.AlgebraicTopology.hhrRegularSliceDim H k := by
  simp [regularSliceCellDim]

@[simp, grind =] theorem regularSliceCellDim_one (H : Subgroup G) (k : ℤ) :
    regularSliceCellDim H k 1 = PaperLib.AlgebraicTopology.hhrRegularSliceDim H k - 1 := by
  simp [regularSliceCellDim]

/-- Norming regular representation spheres $N_K^H(S^{k\rho_K}) \simeq S^{k\rho_H}$ scales the
regular slice cell dimension by the subgroup relative index $[H : K]$. -/
theorem hhrRegularSliceDim_mul_relIndex {K H : Subgroup G} (hKH : K ≤ H) (k : ℤ) :
    PaperLib.AlgebraicTopology.hhrRegularSliceDim H k =
      (K.relIndex H : ℤ) * PaperLib.AlgebraicTopology.hhrRegularSliceDim K k := by
  have hcard : Nat.card (K.subgroupOf H) * K.relIndex H = Nat.card H :=
    Subgroup.card_mul_index (K.subgroupOf H)
  have hsub : Nat.card (K.subgroupOf H) = Nat.card K :=
    Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKH).toEquiv
  rw [PaperLib.AlgebraicTopology.hhrRegularSliceDim_def,
    PaperLib.AlgebraicTopology.hhrRegularSliceDim_def, ← hcard, hsub]; push_cast; ring

/-- Norming from $H \le G$ to the ambient group $\top = G$ scales regular slice cell dimension by
$[G : H]$. -/
theorem regularSliceCellDim_top_zero_eq_index_mul (H : Subgroup G) (k : ℤ) :
    regularSliceCellDim (⊤ : Subgroup G) k 0 =
      (H.index : ℤ) * regularSliceCellDim H k 0 := by
  rw [regularSliceCellDim_zero, regularSliceCellDim_zero,
    hhrRegularSliceDim_mul_relIndex (le_top : H ≤ ⊤), Subgroup.relIndex_top_right]

/-- Strict $(> m - 1)$ slice-connectivity scaling: for every group $G$, subgroups $K, H \le G$,
and integers $m, d \in \mathbb{Z}$, $d > m - 1$ implies $[H : K] d > [H : K] m - 1$. -/
theorem sliceConnectivity_mul_relIndex {K H : Subgroup G} {m d : ℤ} (hd : m - 1 < d) :
    (K.relIndex H : ℤ) * m - 1 < (K.relIndex H : ℤ) * d := by
  have hmul : (K.relIndex H : ℤ) * m ≤ (K.relIndex H : ℤ) * d :=
    mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
  omega

end SliceDimensions

/-- Stable stem $2^{j+1} - 2 \in \mathbb{Z}$ of the $j$-th Kervaire invariant problem. -/
@[expose] def kervaireStem (j : ℕ) : ℤ := (2 : ℤ) ^ (j + 1) - 2

/-- Unfolding formula for `kervaireStem`. -/
theorem kervaireStem_def (j : ℕ) : kervaireStem j = (2 : ℤ) ^ (j + 1) - 2 := rfl

/-- The first Kervaire stem is `kervaireStem 1 = 2`. -/
theorem kervaireStem_one : kervaireStem 1 = 2 := by norm_num [kervaireStem]
/-- The second Kervaire stem is `kervaireStem 2 = 6`. -/
theorem kervaireStem_two : kervaireStem 2 = 6 := by norm_num [kervaireStem]
/-- The third Kervaire stem is `kervaireStem 3 = 14`. -/
theorem kervaireStem_three : kervaireStem 3 = 14 := by norm_num [kervaireStem]
/-- The fourth Kervaire stem is `kervaireStem 4 = 30`. -/
theorem kervaireStem_four : kervaireStem 4 = 30 := by norm_num [kervaireStem]
/-- The fifth Kervaire stem is `kervaireStem 5 = 62`. -/
theorem kervaireStem_five : kervaireStem 5 = 62 := by norm_num [kervaireStem]
/-- The sixth Kervaire stem is `kervaireStem 6 = 126`. -/
theorem kervaireStem_six : kervaireStem 6 = 126 := by norm_num [kervaireStem]
/-- The seventh Kervaire stem is `kervaireStem 7 = 254`. -/
theorem kervaireStem_seven : kervaireStem 7 = 254 := by norm_num [kervaireStem]

/-- Strict monotonicity of `kervaireStem`. -/
theorem kervaireStem_strictMono : StrictMono kervaireStem := fun a b hab ↦ by
  simp only [kervaireStem]
  have hp : (2 : ℤ) ^ (a + 1) < (2 : ℤ) ^ (b + 1) :=
    pow_lt_pow_right₀ (by norm_num) (Nat.add_lt_add_right hab 1)
  omega

/-- For every $j \ge 7$, $2^{j+1} - 2 = -2 + 256 \cdot 2^{j - 7}$. -/
theorem kervaireStem_eq_neg_two_add_mul_256 {j : ℕ} (hj : 7 ≤ j) :
    kervaireStem j = -2 + 256 * (2 : ℤ) ^ (j - 7) := by
  have hsplit : j + 1 = 8 + (j - 7) := by omega
  rw [kervaireStem, hsplit, pow_add]; norm_num; ring

/-- For every $j \ge 7$, $2^{j+1} - 2 \equiv 254 \equiv -2 \pmod{256}$, whereas for $j = 6$ we have
$2^7 - 2 = 126 \not\equiv -2 \pmod{256}$. -/
theorem kervaireStem_mod_256_of_seven_le {j : ℕ} (hj : 7 ≤ j) :
    kervaireStem j % 256 = 254 ∧ (-2 : ℤ) % 256 = 254 ∧
      kervaireStem 6 % 256 ≠ (-2 : ℤ) % 256 := by
  rw [kervaireStem_eq_neg_two_add_mul_256 hj, Int.add_mul_emod_self_left]; decide

/-! ### 2. Genuine Equivariant Slice-Norm Filtration Carrier and Non-Degenerate `C₂` Witness -/

/-- **Hill–Hopkins–Ravenel Equivariant Slice-Norm Tower** over a finite group $G$ and an ambient
non-equivariant pretriangulated category $C_0$: packages subgroup-indexed equivariant stable
categories `Sp H`, antitone regular slice filtrations `sliceGE H` with slice localizations `P H n`,
contravariant restriction functors `res` and covariant indexed-smash norm functors `norm` (with
identity and composition natural isomorphisms and norm scaling slice connectivity by
`K.relIndex H`), geometric fixed-point functors satisfying $\Phi^H \circ N_K^H \cong \Phi^K$,
and $0$-slice Eilenberg–MacLane functors `homotopyMackeyZero` / `emSpectrum` satisfying
$\underline{\pi}_0 \circ H \cong \mathrm{Id}$ and $P_0^0 X \cong H\underline{\pi}_0(X)$. -/
structure EquivariantSliceNorm (G : Type u) [Group G] [Finite G]
    (C₀ : Type u₀) [Category.{v₀} C₀]
    (Sp : Subgroup G → Type v)
    [∀ H, Category.{w} (Sp H)] [∀ H, HasZeroObject (Sp H)] [∀ H, Preadditive (Sp H)]
    [∀ H, HasShift (Sp H) ℤ] [∀ H (n : ℤ), (shiftFunctor (Sp H) n).Additive]
    [∀ H, Pretriangulated (Sp H)]
    (sliceGE : ∀ H : Subgroup G, ℤ → ObjectProperty (Sp H))
    [∀ H, CategoryTheory.IsSliceFiltration (sliceGE H)] where
  /-- Functorial Bousfield slice localizations $P^n$ killing $\tau_{\ge n + 1}^H$. -/
  P : ∀ (H : Subgroup G) (n : ℤ), CategoryTheory.BousfieldLocalization (sliceGE H (n + 1))
  /-- Contravariant restriction functors $\mathrm{res}_K^H : \mathrm{Sp}^H \to \mathrm{Sp}^K$. -/
  res : ∀ {K H : Subgroup G}, K ≤ H → (Sp H ⥤ Sp K)
  /-- Self-restriction is naturally isomorphic to the identity:
  $\mathrm{res}_H^H \cong \mathrm{Id}_{\mathrm{Sp}^H}$. -/
  resIdIso : ∀ (H : Subgroup G), res (le_rfl : H ≤ H) ≅ 𝟭 (Sp H)
  /-- Contravariant functoriality of restriction across $J \le K \le H$:
  $\mathrm{res}_J^K \circ \mathrm{res}_K^H \cong \mathrm{res}_J^H$. -/
  resCompIso : ∀ {J K H : Subgroup G} (hJK : J ≤ K) (hKH : K ≤ H),
    res hKH ⋙ res hJK ≅ res (hJK.trans hKH)
  /-- Restriction commutes with slice localization:
  $\mathrm{res}_K^H(P^n X) \cong P^n(\mathrm{res}_K^H X)$. -/
  res_sliceLocIso : ∀ {K H : Subgroup G} (h : K ≤ H) (n : ℤ) (X : Sp H),
    Nonempty ((res h).obj ((P H n).loc.obj X) ≅ (P K n).loc.obj ((res h).obj X))
  /-- Hill–Hopkins–Ravenel indexed-smash norm functors $N_K^H : \mathrm{Sp}^K \to \mathrm{Sp}^H$. -/
  norm : ∀ {K H : Subgroup G}, K ≤ H → (Sp K ⥤ Sp H)
  /-- Self-norm is naturally isomorphic to the identity:
  $N_H^H \cong \mathrm{Id}_{\mathrm{Sp}^H}$ (HHR §2.3). -/
  normIdIso : ∀ (H : Subgroup G), norm (le_rfl : H ≤ H) ≅ 𝟭 (Sp H)
  /-- Transitivity of the norm across $J \le K \le H$:
  $N_K^H \circ N_J^K \cong N_J^H$ (HHR §2.3). -/
  normCompIso : ∀ {J K H : Subgroup G} (hJK : J ≤ K) (hKH : K ≤ H),
    norm hJK ⋙ norm hKH ≅ norm (hJK.trans hKH)
  /-- Geometric fixed-point functor $\Phi^H : \mathrm{Sp}^H \to C_0$. -/
  geomFixed : ∀ H : Subgroup G, Sp H ⥤ C₀
  /-- Geometric fixed points commute naturally with the norm:
  $\Phi^H \circ N_K^H \cong \Phi^K$. -/
  geomFixedNormIso : ∀ {K H : Subgroup G} (h : K ≤ H),
    norm h ⋙ geomFixed H ≅ geomFixed K
  /-- Zero-th homotopy Mackey functor $\underline{\pi}_0 : \mathrm{Sp}^H \to \mathrm{Mack}_H$. -/
  homotopyMackeyZero : ∀ H : Subgroup G, Sp H ⥤ MackeyFunctor.{0, u, wₘ} ℤ H
  /-- Equivariant Eilenberg–MacLane functor $H(-) : \mathrm{Mack}_H \to \mathrm{Sp}^H$. -/
  emSpectrum : ∀ H : Subgroup G, MackeyFunctor.{0, u, wₘ} ℤ H ⥤ Sp H
  /-- Zero-th homotopy Mackey functor recovers Eilenberg–MacLane inputs:
  $\underline{\pi}_0 \circ H \cong \mathrm{Id}$. -/
  homotopyMackeyZeroEmIso : ∀ (H : Subgroup G),
    emSpectrum H ⋙ homotopyMackeyZero H ≅ 𝟭 (MackeyFunctor.{0, u, wₘ} ℤ H)
  /-- Restriction preserves slice connectivity $\tau_{\ge m}$. -/
  res_sliceGE : ∀ {K H : Subgroup G} (h : K ≤ H) {m : ℤ} {X : Sp H},
    CategoryTheory.IsSliceGE (sliceGE H) m X →
      CategoryTheory.IsSliceGE (sliceGE K) m ((res h).obj X)
  /-- Norm multiplies $(> m - 1)$ slice connectivity by $[H : K]$ (HHR Theorem 4.19). -/
  norm_sliceGE : ∀ {K H : Subgroup G} (h : K ≤ H) {m : ℤ} {X : Sp K},
    CategoryTheory.IsSliceGE (sliceGE K) m X →
      CategoryTheory.IsSliceGE (sliceGE H) ((K.relIndex H : ℤ) * m) ((norm h).obj X)
  /-- Every Eilenberg–MacLane spectrum $H M$ is pure $0$-slice. -/
  em_isSlice_zero : ∀ (H : Subgroup G) (M : MackeyFunctor.{0, u, wₘ} ℤ H),
    CategoryTheory.IsSlice (sliceGE H) 0 ((emSpectrum H).obj M)
  /-- For every $(-1)$-connected $H$-spectrum $X$ ($\tau_{\ge 0}^H X$), the $0$-slice $P_0^0 X$ is
  canonically isomorphic to $H\underline{\pi}_0(X)$ (HHR Proposition 4.50). -/
  zeroSliceIsoEm : ∀ (H : Subgroup G) (X : Sp H),
    CategoryTheory.IsSliceGE (sliceGE H) 0 X →
      Nonempty (((CategoryTheory.sliceFunctor (P H) 0).obj X) ≅
        (emSpectrum H).obj ((homotopyMackeyZero H).obj X))

namespace EquivariantSliceNorm

variable {G : Type u} [Group G] [Finite G] {C₀ : Type u₀} [Category.{v₀} C₀]
  {Sp : Subgroup G → Type v} [∀ H, Category.{w} (Sp H)] [∀ H, HasZeroObject (Sp H)]
  [∀ H, Preadditive (Sp H)] [∀ H, HasShift (Sp H) ℤ] [∀ H (n : ℤ), (shiftFunctor (Sp H) n).Additive]
  [∀ H, Pretriangulated (Sp H)] {sliceGE : ∀ H : Subgroup G, ℤ → ObjectProperty (Sp H)}
  [∀ H, CategoryTheory.IsSliceFiltration (sliceGE H)]

/-- Self-norm agrees naturally with self-restriction: $N_H^H \cong \mathrm{res}_H^H$. -/
@[expose] def normReflIsoRes (S : EquivariantSliceNorm.{u, v, w, u₀, v₀, wₘ} G C₀ Sp sliceGE)
    (H : Subgroup G) : S.norm (le_rfl : H ≤ H) ≅ S.res (le_rfl : H ≤ H) :=
  S.normIdIso H ≪≫ (S.resIdIso H).symm

/-- Objectwise identification $\underline{\pi}_0(H M) \cong M$ for any $H$-Mackey functor $M$. -/
@[expose] def homotopyMackeyZeroEmObjIso
    (S : EquivariantSliceNorm.{u, v, w, u₀, v₀, wₘ} G C₀ Sp sliceGE)
    (H : Subgroup G) (M : MackeyFunctor.{0, u, wₘ} ℤ H) :
    (S.homotopyMackeyZero H).obj ((S.emSpectrum H).obj M) ≅ M :=
  (S.homotopyMackeyZeroEmIso H).app M

/-- Transitive norm slice connectivity across $J \le K \le H$: if $X \in \mathrm{Sp}^J$ is slice
$\ge m$, then $N_K^H(N_J^K X)$ is slice $\ge [H : J] \cdot m$. -/
theorem norm_comp_sliceGE (S : EquivariantSliceNorm.{u, v, w, u₀, v₀, wₘ} G C₀ Sp sliceGE)
    {J K H : Subgroup G} (hJK : J ≤ K) (hKH : K ≤ H) {m : ℤ} {X : Sp J}
    (hX : CategoryTheory.IsSliceGE (sliceGE J) m X) :
    CategoryTheory.IsSliceGE (sliceGE H) ((J.relIndex H : ℤ) * m)
      ((S.norm hKH).obj ((S.norm hJK).obj X)) := by
  have h2 := S.norm_sliceGE hKH (S.norm_sliceGE hJK hX)
  have hidx : (K.relIndex H : ℤ) * ((J.relIndex K : ℤ) * m) = (J.relIndex H : ℤ) * m := by
    rw [← Subgroup.relIndex_mul_relIndex J K H hJK hKH]; push_cast; ring
  rwa [hidx] at h2

/-- Norming to $\top = G$ lifts slice connectivity $\ge m$ to $[G : H] \cdot m$. -/
theorem norm_top_sliceGE (S : EquivariantSliceNorm.{u, v, w, u₀, v₀, wₘ} G C₀ Sp sliceGE)
    (H : Subgroup G) {m : ℤ} {X : Sp H} (hX : CategoryTheory.IsSliceGE (sliceGE H) m X) :
    CategoryTheory.IsSliceGE (sliceGE ⊤) ((H.index : ℤ) * m) ((S.norm (le_top : H ≤ ⊤)).obj X) := by
  simpa [Subgroup.relIndex_top_right] using S.norm_sliceGE (le_top : H ≤ ⊤) hX

/-- Geometric fixed points compose naturally across $J \le K \le H$:
$\Phi^H \circ N_K^H \circ N_J^K \cong \Phi^J$. -/
@[expose] def geomFixedNormTransIso
    (S : EquivariantSliceNorm.{u, v, w, u₀, v₀, wₘ} G C₀ Sp sliceGE)
    {J K H : Subgroup G} (hJK : J ≤ K) (hKH : K ≤ H) :
    S.norm hJK ⋙ S.norm hKH ⋙ S.geomFixed H ≅ S.geomFixed J :=
  Functor.isoWhiskerLeft (S.norm hJK) (S.geomFixedNormIso hKH) ≪≫ S.geomFixedNormIso hJK

/-- On any $(-1)$-connected $H$-spectrum $X$, every negative slice truncation $P^m X$ ($m < 0$) is
a zero object. -/
theorem isZero_neg_sliceLoc_of_connective
    (S : EquivariantSliceNorm.{u, v, w, u₀, v₀, wₘ} G C₀ Sp sliceGE)
    (H : Subgroup G) {m : ℤ} (hm : m < 0) {X : Sp H}
    (hX : CategoryTheory.IsSliceGE (sliceGE H) 0 X) : IsZero ((S.P H m).loc.obj X) := by
  have hge := hX.mono CategoryTheory.IsSliceFiltration.antitone (by omega : m + 1 ≤ 0)
  have hle := CategoryTheory.isSliceLE_loc (S.P H) m X
  have hzeroHom : (S.P H m).η.app X = 0 :=
    CategoryTheory.eq_zero_of_isSliceGE_of_isSliceLE_hom
      CategoryTheory.IsSliceFiltration.antitone (by omega) hge hle ((S.P H m).η.app X)
  exact (IsZero.iff_id_eq_zero _).mpr
    (((S.P H m).bijective_precomp_η_of_shiftOne X hle).1 (by simp [hzeroHom]))

/-- On any $(-1)$-connected $H$-spectrum $X$, restricting a negative slice truncation $P^m X$
($m < 0$) to $K \le H$ yields a zero object. -/
theorem isZero_res_neg_sliceLoc_of_connective
    (S : EquivariantSliceNorm.{u, v, w, u₀, v₀, wₘ} G C₀ Sp sliceGE)
    {K H : Subgroup G} (h : K ≤ H) {m : ℤ} (hm : m < 0) {X : Sp H}
    (hX : CategoryTheory.IsSliceGE (sliceGE H) 0 X) :
    IsZero ((S.res h).obj ((S.P H m).loc.obj X)) := by
  obtain ⟨e⟩ := S.res_sliceLocIso h m X
  exact (S.isZero_neg_sliceLoc_of_connective K hm (S.res_sliceGE h hX)).of_iso e

/-- Slice localizations intertwine self-norm and self-restriction:
$P^n(N_H^H X) \cong P^n(\mathrm{res}_H^H X)$. -/
theorem sliceLoc_norm_refl_iso (S : EquivariantSliceNorm.{u, v, w, u₀, v₀, wₘ} G C₀ Sp sliceGE)
    (H : Subgroup G) (n : ℤ) (X : Sp H) :
    Nonempty ((S.P H n).loc.obj ((S.norm (le_rfl : H ≤ H)).obj X) ≅
      (S.P H n).loc.obj ((S.res (le_rfl : H ≤ H)).obj X)) :=
  ⟨(S.P H n).loc.mapIso ((S.normReflIsoRes H).app X)⟩

end EquivariantSliceNorm

section DerivedTStructureSlice

variable (A : Type v) [Category.{w} A] [Abelian A] [HasDerivedCategory A]

/-- Homological slice filtration on `DerivedCategory A`: `τ n = t.le (-n)` for the standard
t-structure `DerivedCategory.TStructure.t`. -/
private def derivedSliceFiltration (n : ℤ) : ObjectProperty (DerivedCategory A) :=
  DerivedCategory.TStructure.t.le (-n)

private lemma derivedSliceFiltration_antitone : Antitone (derivedSliceFiltration A) :=
  fun _ _ hab ↦ DerivedCategory.TStructure.t.le_monotone (neg_le_neg hab)

private instance (n : ℤ) : (derivedSliceFiltration A n).ContainsZero :=
  ⟨⟨0, isZero_zero _, DerivedCategory.TStructure.t.le_of_isLE 0 (-n)⟩⟩

private instance (n : ℤ) : (derivedSliceFiltration A n).IsClosedUnderIsomorphisms :=
  DerivedCategory.TStructure.t.le_isClosedUnderIsomorphisms (-n)

private instance (n : ℤ) : (derivedSliceFiltration A n).IsStableUnderShiftBy (1 : ℤ) :=
  ⟨fun X hX ↦ DerivedCategory.TStructure.t.le_monotone (by omega : -n - 1 ≤ -n) _
    (DerivedCategory.TStructure.t.le_shift (-n) (1 : ℤ) (-n - 1) (by omega) X hX)⟩

private instance (n : ℤ) : (derivedSliceFiltration A n).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ ↦ by
    have : DerivedCategory.TStructure.t.IsLE T.obj₂ (-n) :=
      DerivedCategory.TStructure.t.isLE₂ T hT (-n) ⟨h₁⟩ ⟨h₃⟩
    exact DerivedCategory.TStructure.t.le_of_isLE T.obj₂ (-n)

private instance instIsSliceFiltrationDerivedSlice :
    CategoryTheory.IsSliceFiltration (derivedSliceFiltration A) where
  antitone := derivedSliceFiltration_antitone A

private lemma derivedSlice_rightOrthogonal {n : ℤ} {X : DerivedCategory A}
    [DerivedCategory.TStructure.t.IsGE X (-n)] :
    (derivedSliceFiltration A (n + 1)).rightOrthogonal X := fun _ f hY ↦
  DerivedCategory.TStructure.t.zero_of_isLE_of_isGE f (-(n + 1)) (-n) (by omega) ⟨hY⟩ inferInstance

/-- Functorial Bousfield slice localization $P^n$ on `DerivedCategory A` from `t.truncLE` and
`t.truncGT`. -/
private def derivedSliceLocalization (n : ℤ) :
    CategoryTheory.BousfieldLocalization (derivedSliceFiltration A (n + 1)) :=
  let t := DerivedCategory.TStructure.t (C := A)
  { coloc := t.truncLE (-(n + 1))
    loc := t.truncGT (-(n + 1))
    ε := t.truncLEι (-(n + 1))
    η := t.truncGTπ (-(n + 1))
    δ := t.truncGTδLE (-(n + 1))
    distinguished := fun X ↦ t.triangleLEGT_distinguished (-(n + 1)) X
    coloc_mem := fun X ↦ (t.isLE_truncLE_obj X (-(n + 1)) (-(n + 1)) le_rfl).le
    loc_mem := fun X ↦
      have : t.IsGE ((t.truncGT (-(n + 1))).obj X) (-n) :=
        t.isGE_truncGT_obj X (-(n + 1)) (-n) (by omega)
      derivedSlice_rightOrthogonal A }

/-- Natural isomorphism `singleFunctor A 0 ⋙ homologyFunctor A 0 ≅ 𝟭 A`. -/
private def singleCompHomologyZeroIso :
    DerivedCategory.singleFunctor A 0 ⋙ DerivedCategory.homologyFunctor A 0 ≅ 𝟭 A :=
  Functor.isoWhiskerRight (DerivedCategory.singleFunctorIsoCompQ A 0)
      (DerivedCategory.homologyFunctor A 0) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (CochainComplex.singleFunctor A 0)
      (DerivedCategory.homologyFunctorFactors A 0) ≪≫
    HomologicalComplex.homologyFunctorSingleIso A (ComplexShape.up ℤ) 0

private lemma isSlice_derived_singleZero (M : A) :
    CategoryTheory.IsSlice (derivedSliceFiltration A) 0
      ((DerivedCategory.singleFunctor A 0).obj M) := by
  have : DerivedCategory.TStructure.t.IsGE ((DerivedCategory.singleFunctor A 0).obj M) (-0) := by
    simpa only [neg_zero] using
      (inferInstance :
        DerivedCategory.TStructure.t.IsGE ((DerivedCategory.singleFunctor A 0).obj M) 0)
  exact ⟨DerivedCategory.TStructure.t.le_of_isLE _ 0, derivedSlice_rightOrthogonal A⟩

private lemma zeroSlice_derived_iso (X : DerivedCategory A)
    (hX : CategoryTheory.IsSliceGE (derivedSliceFiltration A) 0 X) :
    Nonempty (((CategoryTheory.sliceFunctor (derivedSliceLocalization A) 0).obj X) ≅
      (DerivedCategory.singleFunctor A 0).obj ((DerivedCategory.homologyFunctor A 0).obj X)) := by
  let t := DerivedCategory.TStructure.t (C := A)
  have hXle : t.IsLE X 0 := ⟨by simpa [derivedSliceFiltration] using hX⟩
  let Y := (t.truncGT (-1)).obj X
  have hYle : t.IsLE Y 0 := t.instIsLEObjTruncGT X (-1) 0
  have hYge : t.IsGE Y 0 := t.isGE_truncGT_obj X (-1) 0 (by omega)
  have hiso1 : ((t.truncLE 0).obj Y) ≅ Y := by
    have : IsIso ((t.truncLEι 0).app Y) := (t.isLE_iff_isIso_truncLEι_app 0 Y).mp hYle
    exact asIso ((t.truncLEι 0).app Y)
  obtain ⟨M, ⟨eYM⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE Y 0
  let T := (t.triangleLEGT (-1)).obj X
  have hT : T ∈ distTriang (DerivedCategory A) := t.triangleLEGT_distinguished (-1) X
  have hL0 : IsZero ((DerivedCategory.homologyFunctor A 0).obj T.obj₁) := by
    have hLle : t.IsLE T.obj₁ (-1) := t.isLE_truncLE_obj X (-1) (-1) le_rfl
    exact DerivedCategory.isZero_of_isLE T.obj₁ (-1) 0 (by omega)
  have hL1 : IsZero ((DerivedCategory.homologyFunctor A 1).obj T.obj₁) := by
    have hLle : t.IsLE T.obj₁ (-1) := t.isLE_truncLE_obj X (-1) (-1) le_rfl
    exact DerivedCategory.isZero_of_isLE T.obj₁ (-1) 1 (by omega)
  have hmono : Mono ((DerivedCategory.homologyFunctor A 0).map T.mor₂) :=
    (DerivedCategory.HomologySequence.mono_homologyMap_mor₂_iff T hT 0).mpr (hL0.eq_of_src _ _)
  have hepi : Epi ((DerivedCategory.homologyFunctor A 0).map T.mor₂) :=
    (DerivedCategory.HomologySequence.epi_homologyMap_mor₂_iff T hT 0 1 rfl).mpr
      (hL1.eq_of_tgt _ _)
  have hIso : IsIso ((DerivedCategory.homologyFunctor A 0).map T.mor₂) := isIso_of_mono_of_epi _
  let eHX : (DerivedCategory.homologyFunctor A 0).obj X ≅ M :=
    @asIso _ _ _ _ _ hIso ≪≫
      (DerivedCategory.homologyFunctor A 0).mapIso eYM ≪≫ (singleCompHomologyZeroIso A).app M
  exact ⟨hiso1 ≪≫ eYM ≪≫ (DerivedCategory.singleFunctor A 0).mapIso eHX.symm⟩

end DerivedTStructureSlice

section C2DerivedSliceModel

private abbrev PV := PeriodicVectorCat ℚ

private lemma isZero_pv_zero_pair : IsZero ((0 : PV), (0 : PV)) :=
  (IsZero.iff_id_eq_zero _).mpr <|
    Prod.hom_ext ((isZero_zero _).eq_of_src _ _) ((isZero_zero _).eq_of_src _ _)

private lemma zmod2_card_top : Nat.card (⊤ : Subgroup (Multiplicative (ZMod 2))) = 2 := by
  rw [Subgroup.card_top, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

private lemma zmod2_subgroup_eq_bot_or_top (H : Subgroup (Multiplicative (ZMod 2))) :
    H = ⊥ ∨ H = ⊤ := by
  have hdvd : Nat.card H ∣ 2 := by
    simpa [Nat.card_eq_fintype_card, ZMod.card] using Subgroup.card_subgroup_dvd_card H
  rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
  · exact Or.inl (Subgroup.card_eq_one.mp h1)
  · exact Or.inr (Subgroup.eq_top_of_card_eq H (by
      rw [h2, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]))

private lemma zmod2_card_bot : Nat.card (⊥ : Subgroup (Multiplicative (ZMod 2))) = 1 :=
  Subgroup.card_bot

private lemma zmod2_bot_lt_top : (⊥ : Subgroup (Multiplicative (ZMod 2))) < ⊤ := by
  rw [lt_top_iff_ne_top]; intro h
  have hc := congrArg (fun S : Subgroup (Multiplicative (ZMod 2)) ↦ Nat.card S) h
  rw [zmod2_card_bot, zmod2_card_top] at hc; omega

private lemma zmod2_relIndex_bot_top : (⊥ : Subgroup (Multiplicative (ZMod 2))).relIndex ⊤ = 2 := by
  rw [Subgroup.relIndex_top_right, Subgroup.index_bot,
    Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

private instance : Subsingleton (⊥ : Subgroup (Multiplicative (ZMod 2))) :=
  ⟨fun a b ↦ Subtype.ext ((Subgroup.mem_bot.mp a.2).trans (Subgroup.mem_bot.mp b.2).symm)⟩

/-- Two-stage filtration on `PV × PV` with slice degrees `1` (first coord) and `2` (second
coord). -/
private def pvTwoStageProp (n : ℤ) : ObjectProperty (PV × PV) :=
  if n ≤ 1 then ⊤ else if n ≤ 2 then prodFstZeroIdeal PV PV else IsZero (C := PV × PV)

private lemma pvTwoStageProp_antitone : Antitone pvTwoStageProp := by
  intro a b hab X hX
  dsimp only [pvTwoStageProp] at hX ⊢
  split_ifs at hX ⊢
  all_goals try first | trivial | omega
  exact (IsZero.iff_id_eq_zero _).mpr (congrArg (fun g : X ⟶ X ↦ g.1)
    ((IsZero.iff_id_eq_zero X).mp hX))

private instance (n : ℤ) : (pvTwoStageProp n).IsTriangulated := by
  dsimp only [pvTwoStageProp]; split_ifs <;> infer_instance

private instance (n : ℤ) : (pvTwoStageProp n).IsClosedUnderIsomorphisms := by
  dsimp only [pvTwoStageProp]; split_ifs <;> infer_instance

private def pvTwoStageLoc (n : ℤ) : BousfieldLocalization (pvTwoStageProp (n + 1)) := by
  dsimp only [pvTwoStageProp]; split_ifs
  · exact topBousfieldLocalization
  · exact prodFstLocalization PV PV
  · exact botBousfieldLocalization

/-- Equivariant category carrier `Sp H` for the concrete $C_2$ slice-norm model:
`DerivedCategory (MackeyFunctor ℤ H) × PeriodicVectorCat ℚ × PeriodicVectorCat ℚ`. -/
abbrev c2SliceSp (H : Subgroup (Multiplicative (ZMod 2))) : Type 1 :=
  DerivedCategory (MackeyFunctor.{0, 0, 0} ℤ H) × PeriodicVectorCat ℚ × PeriodicVectorCat ℚ

/-- Slice filtration on `c2SliceSp H`: homological t-structure filtration on
`DerivedCategory (MackeyFunctor ℤ H)` paired with slice degrees `1` and `2` on `PV × PV`. -/
def c2SliceFiltration (H : Subgroup (Multiplicative (ZMod 2))) (n : ℤ) :
    ObjectProperty (c2SliceSp H) :=
  fun X ↦ derivedSliceFiltration (MackeyFunctor.{0, 0, 0} ℤ H) n X.1 ∧ pvTwoStageProp n X.2

private lemma c2SliceFiltration_antitone (H : Subgroup (Multiplicative (ZMod 2))) :
    Antitone (c2SliceFiltration H) :=
  fun _ _ hab _ hX ↦ ⟨derivedSliceFiltration_antitone _ hab _ hX.1,
    pvTwoStageProp_antitone hab _ hX.2⟩

private instance (H : Subgroup (Multiplicative (ZMod 2))) (n : ℤ) :
    (c2SliceFiltration H n).ContainsZero :=
  ⟨⟨(0, (0, 0)),
    (IsZero.iff_id_eq_zero _).mpr
      (Prod.hom_ext ((isZero_zero _).eq_of_src _ _) (isZero_pv_zero_pair.eq_of_src _ _)),
    ⟨DerivedCategory.TStructure.t.le_of_isLE 0 (-n),
      (pvTwoStageProp n).prop_of_isZero isZero_pv_zero_pair⟩⟩⟩

private instance (H : Subgroup (Multiplicative (ZMod 2))) (n : ℤ) :
    (c2SliceFiltration H n).IsClosedUnderIsomorphisms where
  of_iso e hX :=
    ⟨(derivedSliceFiltration _ n).prop_of_iso ((CategoryTheory.Prod.fst _ _).mapIso e) hX.1,
      (pvTwoStageProp n).prop_of_iso ((CategoryTheory.Prod.snd _ _).mapIso e) hX.2⟩

private instance (H : Subgroup (Multiplicative (ZMod 2))) (n : ℤ) :
    (c2SliceFiltration H n).IsStableUnderShiftBy (1 : ℤ) :=
  ⟨fun _ hX ↦ ⟨ObjectProperty.IsStableUnderShiftBy.le_shift (P := derivedSliceFiltration _ n)
      (a := (1 : ℤ)) _ hX.1,
    ObjectProperty.IsStableUnderShiftBy.le_shift (P := pvTwoStageProp n) (a := (1 : ℤ)) _ hX.2⟩⟩

private instance (H : Subgroup (Multiplicative (ZMod 2))) (n : ℤ) :
    (c2SliceFiltration H n).IsTriangulatedClosed₂ :=
  .mk fun T hT h₁ h₃ ↦ by
    have h₁₂ := ObjectProperty.IsTriangulatedClosed₂.ext₂' (P := derivedSliceFiltration _ n)
      ((CategoryTheory.Prod.fst _ _).mapTriangle.obj T)
      ((CategoryTheory.Prod.fst _ _).map_distinguished T hT) h₁.1 h₃.1
    have h₂₂ := ObjectProperty.IsTriangulatedClosed₂.ext₂' (P := pvTwoStageProp n)
      ((CategoryTheory.Prod.snd _ _).mapTriangle.obj T)
      ((CategoryTheory.Prod.snd _ _).map_distinguished T hT) h₁.2 h₃.2
    rcases h₁₂ with ⟨Y₁, hY₁, ⟨e₁⟩⟩
    rcases h₂₂ with ⟨Y₂, hY₂, ⟨e₂⟩⟩
    exact ⟨(Y₁, Y₂), ⟨hY₁, hY₂⟩, ⟨e₁.prod e₂⟩⟩

/-- `IsSliceFiltration` instance for `c2SliceFiltration H`. -/
scoped instance instIsSliceFiltrationC2Slice (H : Subgroup (Multiplicative (ZMod 2))) :
    CategoryTheory.IsSliceFiltration (c2SliceFiltration H) where
  antitone := c2SliceFiltration_antitone H

/-- Product Bousfield localization on `c2SliceSp H`. -/
private def c2SliceLoc (H : Subgroup (Multiplicative (ZMod 2))) (n : ℤ) :
    BousfieldLocalization (c2SliceFiltration H (n + 1)) :=
  let L₁ := derivedSliceLocalization (MackeyFunctor.{0, 0, 0} ℤ H) n
  let L₂ := pvTwoStageLoc n
  { coloc := L₁.coloc.prod L₂.coloc
    loc := L₁.loc.prod L₂.loc
    ε := { app := fun X ↦ (L₁.ε.app X.1, L₂.ε.app X.2)
           naturality := fun _ _ f ↦ Prod.hom_ext (L₁.ε.naturality f.1) (L₂.ε.naturality f.2) }
    η := { app := fun X ↦ (L₁.η.app X.1, L₂.η.app X.2)
           naturality := fun _ _ f ↦ Prod.hom_ext (L₁.η.naturality f.1) (L₂.η.naturality f.2) }
    δ := { app := fun X ↦ (L₁.δ.app X.1, L₂.δ.app X.2)
           naturality := fun _ _ f ↦ Prod.hom_ext (L₁.δ.naturality f.1) (L₂.δ.naturality f.2) }
    distinguished := fun X ↦
      prod_triangle_distinguished (L₁.distinguished X.1) (L₂.distinguished X.2)
    coloc_mem := fun X ↦ ⟨L₁.coloc_mem X.1, L₂.coloc_mem X.2⟩
    loc_mem := fun X _ f hY ↦ Prod.hom_ext (L₁.loc_mem X.1 f.1 hY.1)
      (L₂.loc_mem X.2 f.2 hY.2) }

private abbrev c2MackeyRestrictTopBot :
    MackeyFunctor.{0, 0, 0} ℤ (⊤ : Subgroup (Multiplicative (ZMod 2))) ⥤
      MackeyFunctor.{0, 0, 0} ℤ (⊥ : Subgroup (Multiplicative (ZMod 2))) :=
  restrictTrivial ℤ (⊤ : Subgroup (Multiplicative (ZMod 2)))
    (⊥ : Subgroup (Multiplicative (ZMod 2)))

private lemma mapDerivedCategory_isLE_of_exact {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [Abelian C₁] [Abelian C₂] [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (X : DerivedCategory C₁) (n : ℤ) [DerivedCategory.TStructure.t.IsLE X n] :
    DerivedCategory.TStructure.t.IsLE (F.mapDerivedCategory.obj X) n := by
  let K := DerivedCategory.Q.objPreimage X
  have e : DerivedCategory.Q.obj K ≅ X := DerivedCategory.Q.objObjPreimageIso X
  have hKle : CochainComplex.IsLE K n := (DerivedCategory.isLE_Q_obj_iff K n).mp
    (DerivedCategory.TStructure.t.isLE_of_iso e.symm n)
  have hFKle : CochainComplex.IsLE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) n := by
    rw [CochainComplex.isLE_iff] at hKle ⊢
    intro i hi
    exact (hKle i hi).map F
  have : DerivedCategory.TStructure.t.IsLE
      ((F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).obj K) n :=
    (DerivedCategory.isLE_Q_obj_iff _ n).mpr hFKle
  exact DerivedCategory.TStructure.t.isLE_of_iso
    ((F.mapDerivedCategoryFactors.app K).symm ≪≫ F.mapDerivedCategory.mapIso e) n

private lemma mapDerivedCategory_isGE_of_exact {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [Abelian C₁] [Abelian C₂] [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (X : DerivedCategory C₁) (n : ℤ) [DerivedCategory.TStructure.t.IsGE X n] :
    DerivedCategory.TStructure.t.IsGE (F.mapDerivedCategory.obj X) n := by
  let K := DerivedCategory.Q.objPreimage X
  have e : DerivedCategory.Q.obj K ≅ X := DerivedCategory.Q.objObjPreimageIso X
  have hKge : CochainComplex.IsGE K n := (DerivedCategory.isGE_Q_obj_iff K n).mp
    (DerivedCategory.TStructure.t.isGE_of_iso e.symm n)
  have hFKge : CochainComplex.IsGE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) n := by
    rw [CochainComplex.isGE_iff] at hKge ⊢
    intro i hi
    exact (hKge i hi).map F
  have : DerivedCategory.TStructure.t.IsGE
      ((F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).obj K) n :=
    (DerivedCategory.isGE_Q_obj_iff _ n).mpr hFKge
  exact DerivedCategory.TStructure.t.isGE_of_iso
    ((F.mapDerivedCategoryFactors.app K).symm ≪≫ F.mapDerivedCategory.mapIso e) n

private lemma mapDerivedCategory_truncGT_iso {C₁ C₂ : Type*} [Category* C₁] [Category* C₂]
    [Abelian C₁] [Abelian C₂] [HasDerivedCategory C₁] [HasDerivedCategory C₂]
    (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (n : ℤ) (X : DerivedCategory C₁) :
    Nonempty (F.mapDerivedCategory.obj ((DerivedCategory.TStructure.t.truncGT n).obj X) ≅
      (DerivedCategory.TStructure.t.truncGT n).obj (F.mapDerivedCategory.obj X)) := by
  let t₁ := DerivedCategory.TStructure.t (C := C₁)
  let t₂ := DerivedCategory.TStructure.t (C := C₂)
  let T := F.mapDerivedCategory.mapTriangle.obj ((t₁.triangleLEGT n).obj X)
  have hT : T ∈ distTriang (DerivedCategory C₂) :=
    F.mapDerivedCategory.map_distinguished _ (t₁.triangleLEGT_distinguished n X)
  have : t₁.IsLE ((t₁.truncLE n).obj X) n := t₁.isLE_truncLE_obj X n n le_rfl
  have : t₁.IsGE ((t₁.truncGT n).obj X) (n + 1) := t₁.isGE_truncGT_obj X n (n + 1) le_rfl
  have h2le : t₂.IsLE T.obj₁ n := mapDerivedCategory_isLE_of_exact F ((t₁.truncLE n).obj X) n
  have h2ge : t₂.IsGE T.obj₃ (n + 1) :=
    mapDerivedCategory_isGE_of_exact F ((t₁.truncGT n).obj X) (n + 1)
  have hIso1 : IsIso ((t₂.truncGT n).map T.mor₂) := t₂.isIso₂_truncGT_map_of_isLE T hT n h2le
  have hIso2 : IsIso ((t₂.truncGTπ n).app T.obj₃) :=
    (t₂.isGE_iff_isIso_truncGTπ_app n (n + 1) rfl T.obj₃).mp h2ge
  exact ⟨@asIso _ _ _ _ _ hIso2 ≪≫ (@asIso _ _ _ _ _ hIso1).symm⟩

private def c2ResFunctor {K H : Subgroup (Multiplicative (ZMod 2))} (h : K ≤ H) :
    c2SliceSp H ⥤ c2SliceSp K := by
  classical
  by_cases hEq : K = H
  · subst hEq; exact 𝟭 (c2SliceSp K)
  · have hK : K = ⊥ := by
      rcases zmod2_subgroup_eq_bot_or_top K with rfl | rfl
      · rfl
      · exact False.elim (hEq (top_unique h).symm)
    have hH : H = ⊤ := by
      rcases zmod2_subgroup_eq_bot_or_top H with rfl | rfl
      · exact False.elim (hEq (le_bot_iff.mp h))
      · rfl
    subst hK hH
    exact c2MackeyRestrictTopBot.mapDerivedCategory.prod (𝟭 (PV × PV))

private def c2NormFunctor {K H : Subgroup (Multiplicative (ZMod 2))} (_h : K ≤ H) :
    c2SliceSp K ⥤ c2SliceSp H := by
  classical
  by_cases hEq : K = H
  · subst hEq; exact 𝟭 (c2SliceSp K)
  · exact
      { obj := fun X ↦ ((0 : DerivedCategory (MackeyFunctor.{0, 0, 0} ℤ H)), (0 : PV), X.2.1)
        map := fun f ↦ (0, 0, f.2.1)
        map_id := fun _ ↦ Prod.hom_ext ((isZero_zero _).eq_of_src _ _)
          (Prod.hom_ext ((isZero_zero _).eq_of_src _ _) rfl)
        map_comp := fun _ _ ↦ Prod.hom_ext ((isZero_zero _).eq_of_src _ _)
          (Prod.hom_ext ((isZero_zero _).eq_of_src _ _) rfl) }

private def c2ZeroPadEmFunctor (H : Subgroup (Multiplicative (ZMod 2))) :
    DerivedCategory (MackeyFunctor.{0, 0, 0} ℤ H) ⥤ c2SliceSp H where
  obj X₀ := (X₀, (0 : PV), (0 : PV))
  map f₀ := (f₀, 0, 0)
  map_id _ := Prod.hom_ext rfl (Prod.hom_ext ((isZero_zero _).eq_of_src _ _)
    ((isZero_zero _).eq_of_src _ _))
  map_comp _ _ := Prod.hom_ext rfl (Prod.hom_ext ((isZero_zero _).eq_of_src _ _)
    ((isZero_zero _).eq_of_src _ _))

/-- Concrete non-degenerate `EquivariantSliceNorm` over $C_2 = \mathbb{Z}/2\mathbb{Z}$ on
`DerivedCategory (MackeyFunctor ℤ H) × PeriodicVectorCat ℚ × PeriodicVectorCat ℚ`:
- $0$-slices are faithfully realized by `DerivedCategory.singleFunctor (MackeyFunctor ℤ H) 0`
  with $\underline{\pi}_0 \circ H \cong \mathrm{Id}$,
- restriction along $\perp \le \top$ acts by the exact derived Mackey restriction functor, and
- norming along $\perp \le \top$ is a functor sending a nonzero pure $1$-slice `(0, V, 0)` to
  the nonzero pure $2$-slice `(0, 0, V)` while naturally preserving geometric fixed points. -/
def c2NontrivialSliceNorm :
    EquivariantSliceNorm.{0, 1, 1, 1, 0, 0} (Multiplicative (ZMod 2)) (PeriodicVectorCat ℚ)
      c2SliceSp c2SliceFiltration where
  P H := c2SliceLoc H
  res h := c2ResFunctor h
  resIdIso H := by classical simp only [c2ResFunctor, ↓reduceDIte]; exact Iso.refl _
  resCompIso {J K H} hJK hKH := by
    classical
    by_cases hJKeq : J = K
    · subst hJKeq; simp only [c2ResFunctor, ↓reduceDIte]; exact Functor.rightUnitor _
    · by_cases hKHeq : K = H
      · subst hKHeq; simp only [c2ResFunctor, ↓reduceDIte]; exact Functor.leftUnitor _
      · exfalso
        rcases zmod2_subgroup_eq_bot_or_top K with rfl | rfl
        · exact hJKeq (le_bot_iff.mp hJK)
        · exact hKHeq (top_unique hKH).symm
  res_sliceLocIso {K H} h n X := by
    classical
    by_cases hEq : K = H
    · subst hEq; simp only [c2ResFunctor, ↓reduceDIte]; exact ⟨Iso.refl _⟩
    · have hK : K = ⊥ := by
        rcases zmod2_subgroup_eq_bot_or_top K with rfl | rfl
        · rfl
        · exact False.elim (hEq (top_unique h).symm)
      have hH : H = ⊤ := by
        rcases zmod2_subgroup_eq_bot_or_top H with rfl | rfl
        · exact False.elim (hEq (le_bot_iff.mp h))
        · rfl
      subst hK hH
      simp only [c2ResFunctor, hEq, ↓reduceDIte]
      obtain ⟨e₁⟩ := mapDerivedCategory_truncGT_iso c2MackeyRestrictTopBot (-(n + 1)) X.1
      dsimp only [c2SliceLoc, derivedSliceLocalization, Functor.prod_obj, Functor.id_obj]
      exact ⟨e₁.prod (Iso.refl ((pvTwoStageLoc n).loc.obj X.2))⟩
  norm h := c2NormFunctor h
  normIdIso H := by classical simp only [c2NormFunctor, ↓reduceDIte]; exact Iso.refl _
  normCompIso {J K H} hJK hKH := by
    classical
    by_cases hJKeq : J = K
    · subst hJKeq; simp only [c2NormFunctor, ↓reduceDIte]; exact Functor.leftUnitor _
    · by_cases hKHeq : K = H
      · subst hKHeq; simp only [c2NormFunctor, ↓reduceDIte]; exact Functor.rightUnitor _
      · exfalso
        rcases zmod2_subgroup_eq_bot_or_top K with rfl | rfl
        · exact hJKeq (le_bot_iff.mp hJK)
        · exact hKHeq (top_unique hKH).symm
  geomFixed H :=
    if Nat.card H = 1 then
      { obj := fun X ↦ X.2.1, map := fun f ↦ f.2.1 }
    else
      { obj := fun X ↦ X.2.2, map := fun f ↦ f.2.2 }
  geomFixedNormIso {K H} h := by
    classical
    by_cases hEq : K = H
    · subst hEq; simp only [c2NormFunctor, ↓reduceDIte]; exact Functor.leftUnitor _
    · obtain ⟨rfl, rfl⟩ : K = ⊥ ∧ H = ⊤ := by
        rcases zmod2_subgroup_eq_bot_or_top K with rfl | rfl <;>
          rcases zmod2_subgroup_eq_bot_or_top H with rfl | rfl <;>
          first | exact ⟨rfl, rfl⟩ | exact absurd h zmod2_bot_lt_top.not_ge | exact absurd rfl hEq
      simp only [c2NormFunctor, hEq, ↓reduceDIte, zmod2_card_bot, zmod2_card_top, ↓reduceIte]
      exact Iso.refl _
  homotopyMackeyZero H := CategoryTheory.Prod.fst _ _ ⋙ DerivedCategory.homologyFunctor _ 0
  emSpectrum H := DerivedCategory.singleFunctor _ 0 ⋙ c2ZeroPadEmFunctor H
  homotopyMackeyZeroEmIso H :=
    NatIso.ofComponents (fun M ↦ (singleCompHomologyZeroIso (MackeyFunctor.{0, 0, 0} ℤ H)).app M)
      (fun f ↦ (singleCompHomologyZeroIso (MackeyFunctor.{0, 0, 0} ℤ H)).hom.naturality f)
  res_sliceGE {K H} h {m} {X} hX := by
    classical
    by_cases hEq : K = H
    · subst hEq; simp only [c2ResFunctor, ↓reduceDIte]; exact hX
    · obtain ⟨rfl, rfl⟩ : K = ⊥ ∧ H = ⊤ := by
        rcases zmod2_subgroup_eq_bot_or_top K with rfl | rfl <;>
          rcases zmod2_subgroup_eq_bot_or_top H with rfl | rfl <;>
          first | exact ⟨rfl, rfl⟩ | exact absurd h zmod2_bot_lt_top.not_ge | exact absurd rfl hEq
      simp only [c2ResFunctor, hEq, ↓reduceDIte]
      have : DerivedCategory.TStructure.t.IsLE X.1 (-m) := ⟨hX.1⟩
      exact ⟨(mapDerivedCategory_isLE_of_exact c2MackeyRestrictTopBot X.1 (-m)).le, hX.2⟩
  norm_sliceGE {K H} h {m} {X} hX := by
    classical
    by_cases hEq : K = H
    · subst hEq
      simp only [c2NormFunctor, ↓reduceDIte, Subgroup.relIndex_self, Nat.cast_one, one_mul]
      exact hX
    · obtain ⟨rfl, rfl⟩ : K = ⊥ ∧ H = ⊤ := by
        rcases zmod2_subgroup_eq_bot_or_top K with rfl | rfl <;>
          rcases zmod2_subgroup_eq_bot_or_top H with rfl | rfl <;>
          first | exact ⟨rfl, rfl⟩ | exact absurd h zmod2_bot_lt_top.not_ge | exact absurd rfl hEq
      simp only [c2NormFunctor, hEq, ↓reduceDIte, zmod2_relIndex_bot_top, Nat.cast_ofNat]
      refine ⟨DerivedCategory.TStructure.t.le_of_isLE 0 (-(2 * m)), ?_⟩
      have hX2 := hX.2
      dsimp only [pvTwoStageProp] at hX2 ⊢
      split_ifs at hX2 ⊢
      all_goals try first | trivial | omega | exact isZero_zero _
      · exact (IsZero.iff_id_eq_zero _).mpr (Prod.hom_ext ((isZero_zero _).eq_of_src _ _)
          (hX2.eq_of_src _ _))
      · exact (IsZero.iff_id_eq_zero _).mpr (Prod.hom_ext ((isZero_zero _).eq_of_src _ _)
          (((IsZero.iff_id_eq_zero _).mpr (congrArg (fun g : X.2 ⟶ X.2 ↦ g.1)
            ((IsZero.iff_id_eq_zero X.2).mp hX2))).eq_of_src _ _))
  em_isSlice_zero H M := by
    have hD := isSlice_derived_singleZero (MackeyFunctor.{0, 0, 0} ℤ H) M
    refine ⟨⟨hD.1, ?_⟩, fun Y f hY ↦ Prod.hom_ext (hD.2 f.1 hY.1)
      (isZero_pv_zero_pair.eq_of_tgt _ _)⟩
    simp [pvTwoStageProp]
  zeroSliceIsoEm H X hX := by
    obtain ⟨eD⟩ := zeroSlice_derived_iso (MackeyFunctor.{0, 0, 0} ℤ H) X.1 hX.1
    have hloc0 : IsZero ((pvTwoStageLoc 0).loc.obj X.2) :=
      (IsZero.iff_id_eq_zero _).mpr ((pvTwoStageLoc 0).loc_mem X.2 (𝟙 _) (by simp [pvTwoStageProp]))
    have hcoloc : IsZero ((pvTwoStageLoc (-1)).coloc.obj ((pvTwoStageLoc 0).loc.obj X.2)) := by
      have : CategoryTheory.IsSliceFiltration pvTwoStageProp :=
        { antitone := pvTwoStageProp_antitone }
      exact CategoryTheory.isZero_sliceFunctor_of_isZero_loc pvTwoStageLoc 0 hloc0
    have ePV :
        (pvTwoStageLoc (-1)).coloc.obj ((pvTwoStageLoc 0).loc.obj X.2) ≅ ((0 : PV), (0 : PV)) :=
      hcoloc.iso isZero_pv_zero_pair
    exact ⟨eD.prod ePV⟩

/-- Non-degeneracy of `c2NontrivialSliceNorm`: there exists an object `X` at $\perp \le C_2$ that is
a nonzero pure $1$-slice whose norm to $\top = C_2$ is a nonzero pure $2$-slice. -/
theorem c2NontrivialSliceNorm_norm_nondeg :
    ∃ X : c2SliceSp ⊥,
      ¬ IsZero X ∧
        CategoryTheory.IsSlice (c2SliceFiltration ⊥) 1 X ∧
        ¬ IsZero ((c2NontrivialSliceNorm.norm
          (bot_le : (⊥ : Subgroup (Multiplicative (ZMod 2))) ≤ ⊤)).obj X) ∧
        CategoryTheory.IsSlice (c2SliceFiltration ⊤) 2
          ((c2NontrivialSliceNorm.norm
            (bot_le : (⊥ : Subgroup (Multiplicative (ZMod 2))) ≤ ⊤)).obj X) := by
  have hUnitNeZero : ¬ IsZero (𝟙_ PV) := PeriodicVectorCat.not_isZero_unit ℚ
  have hne : (⊥ : Subgroup (Multiplicative (ZMod 2))) ≠ ⊤ := zmod2_bot_lt_top.ne
  refine ⟨((0 : DerivedCategory
      (MackeyFunctor.{0, 0, 0} ℤ (⊥ : Subgroup (Multiplicative (ZMod 2))))),
    𝟙_ PV, (0 : PV)), ?_, ?_, ?_, ?_⟩
  · intro h0
    have hid := (IsZero.iff_id_eq_zero _).mp h0
    exact hUnitNeZero ((IsZero.iff_id_eq_zero _).mpr (congrArg (fun g ↦ g.2.1) hid))
  · refine ⟨⟨DerivedCategory.TStructure.t.le_of_isLE 0 (-1), by simp [pvTwoStageProp]⟩,
      fun Y f hY ↦ Prod.hom_ext ((isZero_zero _).eq_of_tgt _ _) (Prod.hom_ext ?_
        ((isZero_zero _).eq_of_tgt _ _))⟩
    have hY2 : IsZero Y.2.1 := by simpa [pvTwoStageProp] using hY.2
    exact hY2.eq_of_src _ _
  · intro h0
    classical
    simp only [c2NontrivialSliceNorm, c2NormFunctor, hne, ↓reduceDIte] at h0
    have hid := (IsZero.iff_id_eq_zero _).mp h0
    exact hUnitNeZero ((IsZero.iff_id_eq_zero _).mpr (congrArg (fun g ↦ g.2.2) hid))
  · classical
    simp only [c2NontrivialSliceNorm, c2NormFunctor, hne, ↓reduceDIte]
    refine ⟨⟨DerivedCategory.TStructure.t.le_of_isLE 0 (-2), by
        simp [pvTwoStageProp, isZero_zero]⟩,
      fun Y f hY ↦ Prod.hom_ext ((isZero_zero _).eq_of_tgt _ _)
        (Prod.hom_ext ((isZero_zero _).eq_of_tgt _ _) ?_)⟩
    have hY2 : IsZero Y.2 := by simpa [pvTwoStageProp] using hY.2
    exact ((IsZero.iff_id_eq_zero _).mpr
      (congrArg (fun g : Y.2 ⟶ Y.2 ↦ g.2) ((IsZero.iff_id_eq_zero Y.2).mp hY2))).eq_of_src _ _

/-- Non-degeneracy of the Eilenberg–MacLane $0$-slice functor on `c2NontrivialSliceNorm`:
$H\underline{\mathbb{Z}}$ at $\top = C_2$ is a nonzero pure $0$-slice whose $\underline{\pi}_0$
recovers $\underline{\mathbb{Z}}$. -/
theorem c2NontrivialSliceNorm_em_nondeg :
    let M := MackeyFunctor.const ℤ (⊤ : Subgroup (Multiplicative (ZMod 2))) ℤ
    ¬ IsZero ((c2NontrivialSliceNorm.emSpectrum ⊤).obj M) ∧
      CategoryTheory.IsSlice (c2SliceFiltration ⊤) 0
        ((c2NontrivialSliceNorm.emSpectrum ⊤).obj M) ∧
      Nonempty ((c2NontrivialSliceNorm.homotopyMackeyZero ⊤).obj
        ((c2NontrivialSliceNorm.emSpectrum ⊤).obj M) ≅ M) := by
  intro M
  refine ⟨fun h0 ↦ ?_, c2NontrivialSliceNorm.em_isSlice_zero ⊤ M,
    ⟨c2NontrivialSliceNorm.homotopyMackeyZeroEmObjIso ⊤ M⟩⟩
  have h1 : IsZero ((c2NontrivialSliceNorm.homotopyMackeyZero ⊤).obj
      ((c2NontrivialSliceNorm.emSpectrum ⊤).obj M)) := by
    have hfst : IsZero (((c2NontrivialSliceNorm.emSpectrum ⊤).obj M).1) :=
      (IsZero.iff_id_eq_zero _).mpr (congrArg (fun g ↦ g.1) ((IsZero.iff_id_eq_zero _).mp h0))
    exact (DerivedCategory.homologyFunctor _ 0).map_isZero hfst
  have hM0 : IsZero M := h1.of_iso (c2NontrivialSliceNorm.homotopyMackeyZeroEmObjIso ⊤ M).symm
  have hid := congrArg (fun η : M ⟶ M ↦ (η.app ⊤) (1 : ℤ)) ((IsZero.iff_id_eq_zero M).mp hM0)
  change (1 : ℤ) = 0 at hid
  exact one_ne_zero hid

end C2DerivedSliceModel

/-! ### 3. General $P$-Periodic Graded Shifts, $256$-Periodic Gap Vanishing, and Sharpness -/

private def castGradedEquiv (B : ℤ → Type w) {a b : ℤ} (h : a = b) : B a ≃ B b := by
  subst h; exact Equiv.refl _

/-- Iterated $P m$-periodicity equivalence $B_{k + P m} \simeq B_k$ for $m \in \mathbb{N}$
from $P$-periodicity equivalences $p_k : B_{k + P} \simeq B_k$. -/
def periodicShiftNatEquiv (B : ℤ → Type w) (P : ℤ) (p : ∀ k : ℤ, B (k + P) ≃ B k) :
    ∀ (m : ℕ) (k : ℤ), B (k + P * (m : ℤ)) ≃ B k
  | 0, k => castGradedEquiv B (by ring)
  | m + 1, k =>
      (castGradedEquiv B
        (show k + P * ((m + 1 : ℕ) : ℤ) = (k + P * (m : ℤ)) + P by push_cast; ring)).trans
        ((p (k + P * (m : ℤ))).trans (periodicShiftNatEquiv B P p m k))

/-- Full $\mathbb{Z}$-indexed $P m$-periodicity equivalence $B_{k + P m} \simeq B_k$ for
$m \in \mathbb{Z}$ from $P$-periodicity equivalences $p_k : B_{k + P} \simeq B_k$. -/
def periodicShiftEquiv (B : ℤ → Type w) (P : ℤ) (p : ∀ k : ℤ, B (k + P) ≃ B k) (m k : ℤ) :
    B (k + P * m) ≃ B k :=
  match m with
  | Int.ofNat n => periodicShiftNatEquiv B P p n k
  | Int.negSucc n =>
      (periodicShiftNatEquiv B P p (n + 1) (k + P * Int.negSucc n)).symm.trans
        (castGradedEquiv B (by
          change k + P * (-(n + 1 : ℤ)) + P * ((n + 1 : ℕ) : ℤ) = k
          push_cast; ring))

/-- Subsingleton vanishing of $B_{2^{j+1}-2}$ for every $j \ge 7$ under $256$-periodicity and the
gap condition `Subsingleton (B (-2))`. -/
theorem subsingleton_kervaireStem_of_periodic {B : ℤ → Type w}
    (p : ∀ k : ℤ, B (k + 256) ≃ B k) (hgap : Subsingleton (B (-2)))
    {j : ℕ} (hj : 7 ≤ j) : Subsingleton (B (kervaireStem j)) := by
  have hstem : kervaireStem j = -2 + 256 * ((2 ^ (j - 7) : ℕ) : ℤ) := by
    rw [kervaireStem_eq_neg_two_add_mul_256 hj]; push_cast; rfl
  exact ((castGradedEquiv B hstem).trans
    (periodicShiftNatEquiv B 256 p (2 ^ (j - 7)) (-2))).injective.subsingleton

/-- **General $256$-periodic graded gap vanishing**: for any $\mathbb{Z}$-graded family $B_*$
equipped with $256$-periodicity equivalences $B_{k+256} \simeq B_k$ and gap vanishing
`Subsingleton (B (-2))`, every element of $B_{2^{j+1}-2}$ vanishes for $j \ge 7$. -/
theorem kervaireStem_graded_eq_zero {B : ℤ → Type w}
    (p : ∀ k : ℤ, B (k + 256) ≃ B k) (hgap : Subsingleton (B (-2)))
    {j : ℕ} (hj : 7 ≤ j) [Zero (B (kervaireStem j))] (y : B (kervaireStem j)) : y = 0 :=
  @Subsingleton.elim _ (subsingleton_kervaireStem_of_periodic p hgap hj) y 0

/-- Concrete $256$-periodic graded subgroup family of $\mathbb{Z}$ supported in stems divisible by
$256$ (`⊤` when $k \equiv 0 \pmod{256}$ and `⊥` otherwise). -/
@[expose] def periodicMod256ZeroSubgroup (k : ℤ) : AddSubgroup ℤ :=
  if k % 256 = 0 then ⊤ else ⊥

/-- $256$-periodicity equivalence for `periodicMod256ZeroSubgroup`. -/
def periodicMod256ZeroSubgroupPeriod (k : ℤ) :
    periodicMod256ZeroSubgroup (k + 256) ≃+ periodicMod256ZeroSubgroup k where
  toFun x := ⟨x.1, by simpa [periodicMod256ZeroSubgroup, show (k + 256) % 256 = k % 256 by omega]
    using x.2⟩
  invFun x := ⟨x.1, by simpa [periodicMod256ZeroSubgroup, show (k + 256) % 256 = k % 256 by omega]
    using x.2⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

/-- At stem $0$, `periodicMod256ZeroSubgroup 0` is isomorphic to $\mathbb{Z}$. -/
def periodicMod256ZeroSubgroupZeroEquiv : periodicMod256ZeroSubgroup 0 ≃+ ℤ where
  toFun x := x.1; invFun z := ⟨z, by simp [periodicMod256ZeroSubgroup]⟩
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl

/-- Concrete instantiation of `kervaireStem_graded_eq_zero` on `periodicMod256ZeroSubgroup`:
nontrivial (`≅ ℤ`) at stem $0$, trivial at stem $-2$, and vanishing in every Kervaire stem
$2^{j+1}-2$ for $j \ge 7$. -/
theorem periodicMod256ZeroSubgroup_gap_instantiation :
    Nontrivial (periodicMod256ZeroSubgroup 0) ∧ Subsingleton (periodicMod256ZeroSubgroup (-2)) ∧
      ∀ {j : ℕ}, 7 ≤ j → ∀ y : periodicMod256ZeroSubgroup (kervaireStem j), y = 0 := by
  have hm2 : Subsingleton (periodicMod256ZeroSubgroup (-2)) := ⟨fun x y ↦ Subtype.ext (by
    have hx := x.2; have hy := y.2
    simp only [periodicMod256ZeroSubgroup, show (-2 : ℤ) % 256 ≠ 0 by decide, ↓reduceIte,
      AddSubgroup.mem_bot] at hx hy; exact hx.trans hy.symm)⟩
  refine ⟨periodicMod256ZeroSubgroupZeroEquiv.symm.injective.nontrivial, hm2, fun hj y ↦
    kervaireStem_graded_eq_zero (B := fun k ↦ ↥(periodicMod256ZeroSubgroup k))
      (fun k ↦ (periodicMod256ZeroSubgroupPeriod k).toEquiv) hm2 hj y⟩

/-- Graded $256$-periodic subgroup family of $\mathbb{Z}$ concentrated in stems congruent to
$126 \pmod{256}$ (`⊤` when $k \equiv 126 \pmod{256}$ and `⊥` otherwise). -/
@[expose] def periodicMod256Subgroup (k : ℤ) : AddSubgroup ℤ :=
  if k % 256 = 126 then ⊤ else ⊥

/-- Graded $256$-periodic abelian group family concentrated in stems congruent to $126 \pmod{256}$,
demonstrating sharpness of the threshold $j \ge 7$. -/
abbrev periodicMod256Group (k : ℤ) : Type := periodicMod256Subgroup k

/-- **Sharpness counterexample at $j = 6$ (dimension $126$)**: `periodicMod256Group` is strictly
$256$-periodic and satisfies the Gap vanishing condition at stem $-2$ (`periodicMod256Group (-2)` is
trivial), yet at $j = 6$ ($2^7 - 2 = 126$) the group `periodicMod256Group (kervaireStem 6)` is
nontrivial (`≅ ℤ`), so Periodicity + Gap + Detection alone do not kill stem $126$. -/
theorem periodicMod256Counterexample_at_six :
    (∀ k : ℤ, Nonempty (periodicMod256Group (k + 256) ≃+ periodicMod256Group k)) ∧
      (∀ x : periodicMod256Group (-2), x = 0) ∧
        Nontrivial (periodicMod256Group (kervaireStem 6)) := by
  refine ⟨fun k ↦ ?_, fun x ↦ ?_, ?_⟩
  · have hsub : periodicMod256Subgroup (k + 256) = periodicMod256Subgroup k := by
      simp [periodicMod256Subgroup, show (k + 256) % 256 = k % 256 by omega]
    unfold periodicMod256Group; rw [hsub]; exact ⟨AddEquiv.refl _⟩
  · have hx := x.2
    simp only [periodicMod256Subgroup, show (-2 : ℤ) % 256 ≠ 126 by decide, ↓reduceIte,
      AddSubgroup.mem_bot] at hx
    exact Subtype.ext hx
  · rw [kervaireStem_six]
    have h126 : (126 : ℤ) % 256 = 126 := by decide
    exact ⟨⟨0, by simp [periodicMod256Subgroup, h126]⟩, ⟨1, by simp [periodicMod256Subgroup, h126]⟩,
      fun h ↦ by have hval : (0 : ℤ) = 1 := congrArg Subtype.val h; omega⟩

/-! ### 4. Genuine `C₈`-Equivariant Orthogonal `Ω`-Spectrum Gap Detection -/

/-- Induced morphism on categorical `C₈`-fixed-point sequential spectra from a `C₈`-equivariant
orthogonal spectrum morphism. -/
def fixedMapOfHom {E F : EquivariantOrthogonalSpectrum.{0, w₁} (Multiplicative (ZMod 8))}
    (f : E ⟶ F) : E.categoricalFixedSpectrum ⊤ ⟶ F.categoricalFixedSpectrum ⊤ :=
  (EquivariantOrthogonalSpectrum.categoricalFixedSpectrumFunctor ⊤).map f

/-- Functorial Hurewicz/detection homomorphism $\pi_k(\mathbb{S}) \to \pi_k^{C_8}(\Omega)$ induced
by an equivariant spectrum morphism `unitMap : 𝕊_{C₈} ⟶ Ω` on categorical $C_8$-fixed-point
stable homotopy groups. -/
def fixedDetectHom {Ω : EquivariantOrthogonalSpectrum.{0, w₁} (Multiplicative (ZMod 8))}
    (unitMap : sphereEquivOrthogonalSpectrum.{0, w₁} (Multiplicative (ZMod 8)) ⟶ Ω) (k : ℤ) :
    ((sphereEquivOrthogonalSpectrum.{0, w₁} (Multiplicative (ZMod 8))).categoricalFixedSpectrum
      ⊤).stableHomotopyGroup k →+ (Ω.categoricalFixedSpectrum ⊤).stableHomotopyGroup k :=
  PaperLib.TopSequentialSpectrum.stableHomotopyGroupMap (fixedMapOfHom unitMap) k

/-- **Derived Gap Vanishing on Categorical $C_8$-Fixed Points**: for any genuine
$C_8$-equivariant orthogonal $\Omega$-spectrum $\Omega$ (`IsGenuineOmegaSpectrum`), geometric
level-$4$ gap vanishing $\pi_2((\Omega_4)^{C_8}) = 0$ implies $\pi_{-2}^{C_8}(\Omega) = 0$
via `isOmegaSpectrum_categoricalFixedSpectrum` and `omegaStableHomotopyGroupNegNatAddEquiv`. -/
theorem subsingleton_neg_two_of_isGenuineOmegaSpectrum
    (Ω : EquivariantOrthogonalSpectrum.{0, w₁} (Multiplicative (ZMod 8)))
    [Ω.IsGenuineOmegaSpectrum]
    (hgap : Subsingleton
      (π_ 2 (((Ω.level 4).fixedPoints ⊤).carrier) ((Ω.level 4).fixedPoints ⊤).basepoint)) :
    Subsingleton ((Ω.categoricalFixedSpectrum ⊤).stableHomotopyGroup (-2)) := by
  have : (Ω.categoricalFixedSpectrum ⊤).IsOmegaSpectrum :=
    EquivariantOrthogonalSpectrum.isOmegaSpectrum_categoricalFixedSpectrum Ω ⊤
  let e := (Ω.categoricalFixedSpectrum ⊤).omegaStableHomotopyGroupNegNatAddEquiv 2
  have hSubAdd : Subsingleton
      (Additive (π_ 2 (((Ω.level 4).fixedPoints ⊤).carrier)
        ((Ω.level 4).fixedPoints ⊤).basepoint)) := Additive.toMul.injective.subsingleton
  exact ⟨fun x y ↦ e.injective (@Subsingleton.elim _ hSubAdd (e x) (e y))⟩

/-- **Kervaire-Stem Gap Vanishing for Genuine $C_8$-$\Omega$-Spectra**: if $\Omega$ is a genuine
$C_8$-$\Omega$-spectrum whose $C_8$-fixed stable stems are $256$-periodic and satisfy the geometric
level-$4$ gap condition $\pi_2((\Omega_4)^{C_8}) = 0$, then $\pi_{2^{j+1}-2}^{C_8}(\Omega) = 0$
for every $j \ge 7$. -/
theorem kervaireStem_fixed_eq_zero_of_isGenuineOmegaSpectrum
    (Ω : EquivariantOrthogonalSpectrum.{0, w₁} (Multiplicative (ZMod 8)))
    [Ω.IsGenuineOmegaSpectrum]
    (hperiod : ∀ k : ℤ,
      (Ω.categoricalFixedSpectrum ⊤).stableHomotopyGroup (k + 256) ≃+
        (Ω.categoricalFixedSpectrum ⊤).stableHomotopyGroup k)
    (hgap : Subsingleton
      (π_ 2 (((Ω.level 4).fixedPoints ⊤).carrier) ((Ω.level 4).fixedPoints ⊤).basepoint))
    {j : ℕ} (hj : 7 ≤ j)
    (y : (Ω.categoricalFixedSpectrum ⊤).stableHomotopyGroup (kervaireStem j)) : y = 0 :=
  kervaireStem_graded_eq_zero (fun k ↦ (hperiod k).toEquiv)
    (subsingleton_neg_two_of_isGenuineOmegaSpectrum Ω hgap) hj y

/-- **Vanishing of Detected Homomorphisms Above Dimension $126$**: for any genuine
$C_8$-$\Omega$-spectrum $\Omega$ with $256$-periodicity and geometric level-$4$ gap vanishing and
any `unitMap : 𝕊_{C₈} ⟶ Ω`, every family of additive homomorphisms
$\Phi_j : \pi_{2^{j+1}-2}(\mathbb{S}) \to \mathbb{Z}/2\mathbb{Z}$ vanishing on
$\ker(\mathrm{fixedDetectHom}\;\mathrm{unitMap})$ for $j \ge 7$ satisfies $\Phi_j = 0$ for all
$j \ge 7$. -/
theorem kervaire_vanishing_of_genuineOmegaSpectrum
    (Ω : EquivariantOrthogonalSpectrum.{0, w₁} (Multiplicative (ZMod 8)))
    [Ω.IsGenuineOmegaSpectrum]
    (unitMap : sphereEquivOrthogonalSpectrum.{0, w₁} (Multiplicative (ZMod 8)) ⟶ Ω)
    (hperiod : ∀ k : ℤ,
      (Ω.categoricalFixedSpectrum ⊤).stableHomotopyGroup (k + 256) ≃+
        (Ω.categoricalFixedSpectrum ⊤).stableHomotopyGroup k)
    (hgap : Subsingleton
      (π_ 2 (((Ω.level 4).fixedPoints ⊤).carrier) ((Ω.level 4).fixedPoints ⊤).basepoint))
    (Φ : ∀ j : ℕ,
      ((sphereEquivOrthogonalSpectrum.{0, w₁}
        (Multiplicative (ZMod 8))).categoricalFixedSpectrum ⊤).stableHomotopyGroup
        (kervaireStem j) →+ ZMod 2)
    (hdet : ∀ (j : ℕ)
      (θ : ((sphereEquivOrthogonalSpectrum.{0, w₁}
        (Multiplicative (ZMod 8))).categoricalFixedSpectrum ⊤).stableHomotopyGroup
        (kervaireStem j)),
      7 ≤ j → Φ j θ ≠ 0 → fixedDetectHom unitMap (kervaireStem j) θ ≠ 0) :
    ∀ j : ℕ, 7 ≤ j → Φ j = 0 := fun j hj ↦ AddMonoidHom.ext fun θ ↦ by
  by_contra hne
  exact hdet j θ hj hne (kervaireStem_fixed_eq_zero_of_isGenuineOmegaSpectrum Ω hperiod hgap hj
    (fixedDetectHom unitMap (kervaireStem j) θ))

/-- **Kervaire Dimension Dichotomy for Genuine $C_8$-$\Omega$-Spectra**: under the hypotheses of
`kervaire_vanishing_of_genuineOmegaSpectrum`, any $j \ge 1$ supporting a class $\theta$ with
$\Phi_j(\theta) = 1$ satisfies $2^{j+1} - 2 \in \{2, 6, 14, 30, 62, 126\}$. -/
theorem kervaire_dimension_dichotomy_of_genuineOmegaSpectrum
    (Ω : EquivariantOrthogonalSpectrum.{0, w₁} (Multiplicative (ZMod 8)))
    [Ω.IsGenuineOmegaSpectrum]
    (unitMap : sphereEquivOrthogonalSpectrum.{0, w₁} (Multiplicative (ZMod 8)) ⟶ Ω)
    (hperiod : ∀ k : ℤ,
      (Ω.categoricalFixedSpectrum ⊤).stableHomotopyGroup (k + 256) ≃+
        (Ω.categoricalFixedSpectrum ⊤).stableHomotopyGroup k)
    (hgap : Subsingleton
      (π_ 2 (((Ω.level 4).fixedPoints ⊤).carrier) ((Ω.level 4).fixedPoints ⊤).basepoint))
    (Φ : ∀ j : ℕ,
      ((sphereEquivOrthogonalSpectrum.{0, w₁}
        (Multiplicative (ZMod 8))).categoricalFixedSpectrum ⊤).stableHomotopyGroup
        (kervaireStem j) →+ ZMod 2)
    (hdet : ∀ (j : ℕ)
      (θ : ((sphereEquivOrthogonalSpectrum.{0, w₁}
        (Multiplicative (ZMod 8))).categoricalFixedSpectrum ⊤).stableHomotopyGroup
        (kervaireStem j)),
      7 ≤ j → Φ j θ ≠ 0 → fixedDetectHom unitMap (kervaireStem j) θ ≠ 0) :
    ∀ j : ℕ, 1 ≤ j →
      (∃ θ, Φ j θ = 1) → kervaireStem j ∈ ({2, 6, 14, 30, 62, 126} : Set ℤ) := by
  have hzero := kervaire_vanishing_of_genuineOmegaSpectrum Ω unitMap hperiod hgap Φ hdet
  intro j h1 ⟨θ, hθ⟩
  by_cases hj6 : j ≤ 6
  · interval_cases j <;> simp [kervaireStem]
  · exfalso; have h0 : Φ j θ = 0 := by rw [hzero j (by omega)]; rfl
    rw [hθ] at h0; exact one_ne_zero h0

/-- **Norm Slice Connectivity, $0$-Slice Eilenberg–MacLane Identification, and HHR Gap Consequence**
(Hill, Hopkins, and Ravenel 2016, *Ann. of Math.* 184, Theorems 4.19, 4.50, and §1.2):
1. If $X \in \mathrm{Sp}^K$ is slice $(> m - 1)$-connected (`IsSliceGE m`), then $N_K^H X$ is slice
   $(> [H : K] m - 1)$-connected (`IsSliceGE ([H : K] * m)`).
2. For any $(-1)$-connected $H$-spectrum $Y$, its $0$-slice $P_0^0 Y$ is isomorphic to
   $H\underline{\pi}_0(Y)$.
3. Given any genuine $C_8$-$\Omega$-spectrum $\Omega$ with $256$-periodicity, geometric level-$4$
   gap vanishing $\pi_2((\Omega_4)^{C_8}) = 0$, and equivariant unit map
   $\mathbb{S}_{C_8} \to \Omega$, any element $\theta \in \pi_{2^{j+1}-2}(\mathbb{S})$ for
   $j \ge 7$ detected nontrivially in $\pi_{2^{j+1}-2}^{C_8}(\Omega)$ must vanish ($\theta = 0$). -/
theorem hhr_slice_norm_gap_consequence
    {G : Type u} [Group G] [Finite G] {C₀ : Type u₀} [Category.{v₀} C₀]
    {Sp : Subgroup G → Type v} [∀ H, Category.{w} (Sp H)]
    [∀ H, HasZeroObject (Sp H)] [∀ H, Preadditive (Sp H)]
    [∀ H, HasShift (Sp H) ℤ] [∀ H (n : ℤ), (shiftFunctor (Sp H) n).Additive]
    [∀ H, Pretriangulated (Sp H)]
    {sliceGE : ∀ H : Subgroup G, ℤ → ObjectProperty (Sp H)}
    [∀ H, CategoryTheory.IsSliceFiltration (sliceGE H)]
    (S : EquivariantSliceNorm.{u, v, w, u₀, v₀, wₘ} G C₀ Sp sliceGE)
    {K H : Subgroup G} (hKH : K ≤ H) {m : ℤ} {X : Sp K}
    (hX : CategoryTheory.IsSliceGE (sliceGE K) m X)
    {Y : Sp H} (hY : CategoryTheory.IsSliceGE (sliceGE H) 0 Y)
    (Ω : EquivariantOrthogonalSpectrum.{0, w₁} (Multiplicative (ZMod 8)))
    [Ω.IsGenuineOmegaSpectrum]
    (unitMap : sphereEquivOrthogonalSpectrum.{0, w₁} (Multiplicative (ZMod 8)) ⟶ Ω)
    (hperiod : ∀ k : ℤ,
      (Ω.categoricalFixedSpectrum ⊤).stableHomotopyGroup (k + 256) ≃+
        (Ω.categoricalFixedSpectrum ⊤).stableHomotopyGroup k)
    (hgap : Subsingleton
      (π_ 2 (((Ω.level 4).fixedPoints ⊤).carrier) ((Ω.level 4).fixedPoints ⊤).basepoint))
    {j : ℕ} (hj : 7 ≤ j)
    (θ : ((sphereEquivOrthogonalSpectrum.{0, w₁}
      (Multiplicative (ZMod 8))).categoricalFixedSpectrum ⊤).stableHomotopyGroup
      (kervaireStem j))
    (hdet : θ ≠ 0 → fixedDetectHom unitMap (kervaireStem j) θ ≠ 0) :
    CategoryTheory.IsSliceGE (sliceGE H) ((K.relIndex H : ℤ) * m) ((S.norm hKH).obj X) ∧
      Nonempty (((CategoryTheory.sliceFunctor (S.P H) 0).obj Y) ≅
        (S.emSpectrum H).obj ((S.homotopyMackeyZero H).obj Y)) ∧
      θ = 0 := by
  refine ⟨S.norm_sliceGE hKH hX, S.zeroSliceIsoEm H Y hY, ?_⟩
  by_contra hne
  exact hdet hne (kervaireStem_fixed_eq_zero_of_isGenuineOmegaSpectrum Ω hperiod hgap hj
    (fixedDetectHom unitMap (kervaireStem j) θ))

/-- Unconditional verification of the geometric level-$4$ gap hypothesis on the genuine
$C_8$-$\Omega$-spectrum witness `contractibleRepSpectrum OrthogonalRep.zmod8SignRep`. -/
theorem subsingleton_piTwo_level4_contractibleRep_zmod8SignRep :
    Subsingleton
      (π_ 2
        ((((contractibleRepSpectrum.{0, w₁}
          OrthogonalRep.zmod8SignRep).level 4).fixedPoints ⊤).carrier)
        (((contractibleRepSpectrum.{0, w₁}
          OrthogonalRep.zmod8SignRep).level 4).fixedPoints ⊤).basepoint) :=
  subsingleton_homotopyGroup_fixedPoints_contractibleRepSpectrum
    OrthogonalRep.zmod8SignRep ⊤ 4 2

example :
    (contractibleRepSpectrum.{0, w₁} OrthogonalRep.zmod8SignRep).IsGenuineOmegaSpectrum ∧
      Subsingleton
        (((contractibleRepSpectrum.{0, w₁}
          OrthogonalRep.zmod8SignRep).categoricalFixedSpectrum ⊤).stableHomotopyGroup
          (-2)) := by
  have := isGenuineOmegaSpectrum_contractibleRepSpectrum.{0, w₁} OrthogonalRep.zmod8SignRep
  exact ⟨inferInstance, subsingleton_neg_two_of_isGenuineOmegaSpectrum
    (contractibleRepSpectrum.{0, w₁} OrthogonalRep.zmod8SignRep)
    subsingleton_piTwo_level4_contractibleRep_zmod8SignRep⟩

end PaperLib.AlgebraicTopology.Equivariant
