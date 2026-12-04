/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Jacobson.AdicSeparated

import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Intersection Flatness, Ohm–Rush Modules, and Chevalley's Criterion

This module develops intersection flatness, weak intersection flatness for ideals, Ohm–Rush content
ideals and Ohm–Rush modules, bridges to `IsHausdorff` and `Module.IsAdicallyIdealSeparated`,
Chevalley's topological approximation criterion for intersection flatness, automatic intersection
flatness over commutative Artinian rings, and concrete separation witnesses, all proved
unconditionally under standard Lean axioms:

1. **Intersection flatness, weak intersection flatness for ideals, and Ohm–Rush content**:
   - `PaperLib.Module.IsIntersectionFlat`,
     `PaperLib.Module.IsWeaklyIntersectionFlatForIdeals`, `PaperLib.Module.ohmRushContent`,
     and `PaperLib.Module.IsOhmRush`, together with their characterizations
     (`PaperLib.Module.isIntersectionFlat_iff`,
     `PaperLib.Module.isWeaklyIntersectionFlatForIdeals_iff`,
     `PaperLib.Module.isOhmRush_iff`, `PaperLib.Module.ohmRushContent_def`,
     `PaperLib.Module.le_ohmRushContent_iff`, `PaperLib.Module.mem_ohmRushContent_iff`,
     `PaperLib.Module.ohmRushContent_zero`, `PaperLib.Module.ohmRushContent_le`).
   - Invariance under $R$-linear equivalences (`PaperLib.LinearEquiv.ohmRushContent_apply`,
     `PaperLib.LinearEquiv.isIntersectionFlat_iff`,
     `PaperLib.LinearEquiv.isWeaklyIntersectionFlatForIdeals_iff`,
     `PaperLib.LinearEquiv.isOhmRush_iff`), identification of $\mathrm{im}(S \otimes_R I \to
     S \otimes_R R)$ with $I S$ under $\rho_S$ (`PaperLib.Module.map_rid_range_lTensor_subtype`),
     the non-flat elementwise characterization
     `PaperLib.Module.isWeaklyIntersectionFlatForIdeals_iff_forall_mem_ohmRushContent_smul_top`,
     the flat Ohm–Rush equivalence
     `PaperLib.Module.isWeaklyIntersectionFlatForIdeals_iff_isOhmRush`, and the implication
     hierarchy (`PaperLib.Module.IsIntersectionFlat.flat`, `PaperLib.Module.IsOhmRush.flat`,
     `PaperLib.Module.IsIntersectionFlat.isWeaklyIntersectionFlatForIdeals`,
     `PaperLib.Module.IsIntersectionFlat.isOhmRush`,
     `PaperLib.Module.IsWeaklyIntersectionFlatForIdeals.mem_ohmRushContent_smul_top`,
     `PaperLib.Module.IsWeaklyIntersectionFlatForIdeals.isOhmRush`,
     `PaperLib.Module.IsOhmRush.isWeaklyIntersectionFlatForIdeals`).
2. **Bridges to `IsHausdorff` and `Module.IsAdicallyIdealSeparated`**:
   - Descent from `PaperLib.Module.IsWeaklyIntersectionFlatForIdeals` to `IsHausdorff` and
     `Module.IsAdicallyIdealSeparated` whenever $\bigcap_{n \in \mathbb{N}} I^n = \bot$, including
     Krull specializations over Noetherian rings at $I \le J(R)$ and Noetherian local rings at
     $I \neq \top$: see `PaperLib.IsHausdorff.of_isWeaklyIntersectionFlatForIdeals`,
     `PaperLib.IsHausdorff.of_isWeaklyIntersectionFlatForIdeals_of_le_jacobson`,
     `PaperLib.IsHausdorff.of_isWeaklyIntersectionFlatForIdeals_of_isLocalRing`,
     `PaperLib.Module.IsAdicallyIdealSeparated.of_forall_fg_isWeaklyIntersectionFlatForIdeals`,
     `PaperLib.Module.IsAdicallyIdealSeparated.of_isWeaklyIntersectionFlatForIdeals`,
     `PaperLib.Module.IsAdicallyIdealSeparated.of_isWeaklyIntersectionFlatForIdeals_of_le_jacobson`,
     and
     `PaperLib.Module.IsAdicallyIdealSeparated.of_isWeaklyIntersectionFlatForIdeals_of_isLocalRing`.
3. **Finite submodule intersections, Chevalley's criterion, and Artinian flatness**:
   - Monotonicity (`PaperLib.Module.range_lTensor_subtype_mono`), commutation of flat base change
     with binary and finite submodule intersections (`PaperLib.Module.range_lTensor_subtype_inf`,
     `PaperLib.Module.range_lTensor_subtype_biInf_finset`, using Mathlib's `lTensor_mkQ` for the
     quotient-kernel description), Chevalley's criterion
     `PaperLib.Module.IsIntersectionFlat.of_flat_of_chevalley`, finite stabilization of arbitrary
     submodule intersections in finitely generated modules over commutative Artinian rings
     (`PaperLib.Submodule.exists_finset_biInf_eq_iInf_of_isArtinianRing`), and automatic
     intersection flatness over commutative Artinian rings
     (`PaperLib.Module.IsIntersectionFlat.of_flat_of_isArtinianRing`,
     `PaperLib.Module.IsOhmRush.of_flat_of_isArtinianRing`,
     `PaperLib.Module.IsWeaklyIntersectionFlatForIdeals.of_flat_of_isArtinianRing`).
4. **Concrete separation witnesses**:
   - Self-witnesses on any commutative ring $R$ (`PaperLib.Module.map_lid_range_lTensor_subtype`,
     `PaperLib.Module.isIntersectionFlat_self`,
     `PaperLib.Module.isWeaklyIntersectionFlatForIdeals_self`, `PaperLib.Module.isOhmRush_self`),
     non-flat failure on $\mathbb{Z}/2\mathbb{Z}$ over $\mathbb{Z}$
     (`PaperLib.Module.not_flat_zmod_two`,
     `PaperLib.Module.not_isWeaklyIntersectionFlatForIdeals_int_zmod_two`,
     `PaperLib.Module.not_isOhmRush_int_zmod_two`,
     `PaperLib.Module.not_isIntersectionFlat_int_zmod_two`), and flat non-Ohm–Rush separation on
     $\mathbb{Q}$ over $\mathbb{Z}$ (`PaperLib.Module.ohmRushContent_int_rat_eq_bot`,
     `PaperLib.Module.not_isWeaklyIntersectionFlatForIdeals_int_rat`,
     `PaperLib.Module.not_isOhmRush_int_rat`,
     `PaperLib.Module.not_isIntersectionFlat_int_rat`).

## Main definitions

* `PaperLib.Module.IsIntersectionFlat`, `PaperLib.Module.isIntersectionFlat_iff`: commutation of
  flat base change $S \otimes_R -$ with arbitrary submodule intersections in finitely generated
  $R$-modules.
* `PaperLib.Module.IsWeaklyIntersectionFlatForIdeals`,
  `PaperLib.Module.isWeaklyIntersectionFlatForIdeals_iff`: commutation of ideal scalar
  multiplication on $S$ with arbitrary intersections of ideals of $R$.
* `PaperLib.Module.ohmRushContent`, `PaperLib.Module.ohmRushContent_def`,
  `PaperLib.Module.IsOhmRush`, `PaperLib.Module.isOhmRush_iff`: Ohm–Rush content ideal $c_S(x)$
  and Ohm–Rush modules.

## Main results

* `PaperLib.Module.le_ohmRushContent_iff`, `PaperLib.Module.mem_ohmRushContent_iff`,
  `PaperLib.Module.ohmRushContent_zero`, `PaperLib.Module.ohmRushContent_le`,
  `PaperLib.LinearEquiv.ohmRushContent_apply`, `PaperLib.LinearEquiv.isIntersectionFlat_iff`,
  `PaperLib.LinearEquiv.isWeaklyIntersectionFlatForIdeals_iff`,
  `PaperLib.LinearEquiv.isOhmRush_iff`: basic content lattice properties and linear-equivalence
  invariance.
* `PaperLib.Module.IsIntersectionFlat.flat`,
  `PaperLib.Module.IsIntersectionFlat.iInf_range_lTensor_subtype`,
  `PaperLib.Module.IsWeaklyIntersectionFlatForIdeals.iInf_smul_top`,
  `PaperLib.Module.IsOhmRush.flat`, `PaperLib.Module.IsOhmRush.mem_ohmRushContent_smul_top`,
  `PaperLib.Module.map_rid_range_lTensor_subtype`,
  `PaperLib.Module.IsIntersectionFlat.isWeaklyIntersectionFlatForIdeals`,
  `PaperLib.Module.IsIntersectionFlat.isOhmRush`,
  `PaperLib.Module.IsWeaklyIntersectionFlatForIdeals.mem_ohmRushContent_smul_top`,
  `PaperLib.Module.isWeaklyIntersectionFlatForIdeals_iff_forall_mem_ohmRushContent_smul_top`,
  `PaperLib.Module.IsWeaklyIntersectionFlatForIdeals.isOhmRush`,
  `PaperLib.Module.IsOhmRush.isWeaklyIntersectionFlatForIdeals`,
  `PaperLib.Module.isWeaklyIntersectionFlatForIdeals_iff_isOhmRush`: the Ohm–Rush equivalence and
  implication hierarchy.
* `PaperLib.IsHausdorff.of_isWeaklyIntersectionFlatForIdeals`,
  `PaperLib.IsHausdorff.of_isWeaklyIntersectionFlatForIdeals_of_le_jacobson`,
  `PaperLib.IsHausdorff.of_isWeaklyIntersectionFlatForIdeals_of_isLocalRing`,
  `PaperLib.Module.IsAdicallyIdealSeparated.of_forall_fg_isWeaklyIntersectionFlatForIdeals`,
  `PaperLib.Module.IsAdicallyIdealSeparated.of_isWeaklyIntersectionFlatForIdeals`,
  `PaperLib.Module.IsAdicallyIdealSeparated.of_isWeaklyIntersectionFlatForIdeals_of_le_jacobson`,
  `PaperLib.Module.IsAdicallyIdealSeparated.of_isWeaklyIntersectionFlatForIdeals_of_isLocalRing`:
  bridges to adic Hausdorffness and adic ideal separatedness.
* `PaperLib.Module.range_lTensor_subtype_mono`, `PaperLib.Module.range_lTensor_subtype_inf`,
  `PaperLib.Module.range_lTensor_subtype_biInf_finset`,
  `PaperLib.Module.IsIntersectionFlat.of_flat_of_chevalley`,
  `PaperLib.Submodule.exists_finset_biInf_eq_iInf_of_isArtinianRing`,
  `PaperLib.Module.IsIntersectionFlat.of_flat_of_isArtinianRing`,
  `PaperLib.Module.IsOhmRush.of_flat_of_isArtinianRing`,
  `PaperLib.Module.IsWeaklyIntersectionFlatForIdeals.of_flat_of_isArtinianRing`: finite submodule
  intersections, Chevalley's criterion, and automatic Artinian intersection flatness.
* `PaperLib.Module.map_lid_range_lTensor_subtype`, `PaperLib.Module.isIntersectionFlat_self`,
  `PaperLib.Module.isWeaklyIntersectionFlatForIdeals_self`, `PaperLib.Module.isOhmRush_self`,
  `PaperLib.Module.not_flat_zmod_two`,
  `PaperLib.Module.not_isWeaklyIntersectionFlatForIdeals_int_zmod_two`,
  `PaperLib.Module.not_isOhmRush_int_zmod_two`,
  `PaperLib.Module.not_isIntersectionFlat_int_zmod_two`,
  `PaperLib.Module.ohmRushContent_int_rat_eq_bot`,
  `PaperLib.Module.not_isWeaklyIntersectionFlatForIdeals_int_rat`,
  `PaperLib.Module.not_isOhmRush_int_rat`,
  `PaperLib.Module.not_isIntersectionFlat_int_rat`: concrete separation witnesses.

## References

* J. Ohm and D. E. Rush, *Content modules and algebras*, Math. Scand. **31** (1972), 49--68.
* M. Hochster and J. Jeffries, *Extensions of primes, flatness, and intersection flatness*, in
  *Commutative Algebra: Expository Papers Dedicated to David Eisenbud on the Occasion of his 75th
  Birthday* (2021), Springer, Cham, 423--481.
* [N. Bourbaki, *Commutative algebra. Chapters 1--7*][bourbaki1989b] (1989), Springer-Verlag,
  Berlin, 2nd printing, Ch. I, §2 & Ch. III, §3, ISBN 3-540-19371-5.
* [H. Matsumura, *Commutative Ring Theory*][matsumura1987] (1987), Cambridge University Press,
  §§7--8, doi:10.1017/CBO9781139171762, ISBN 9781139171762.

## Tags

intersection flat, Ohm-Rush module, content ideal, Chevalley criterion, Artinian ring,
adic separatedness
-/

public section

namespace PaperLib

open TensorProduct

/- `R`, the test modules `M`, and the index types `ι` are placed in the same universe `u` so that
`IsIntersectionFlat R S : Prop` and `IsWeaklyIntersectionFlatForIdeals R S : Prop` do not carry
dangling universe parameters for `M` or `ι`, while `S : Type v` remains in an independent
universe `v`. -/
universe u v

section OhmRushAndAdicBridges

namespace Module

variable (R : Type u) [CommRing R]

/-- Over a commutative ring $R$, an $R$-module $S$ is *intersection-flat* if $S$ is flat over $R$
(`Module.Flat`) and for every finitely generated $R$-module $M$ and every family
$\{N_i\}_{i \in \iota}$ of submodules of $M$,
$\bigcap_{i \in \iota} \mathrm{im}(S \otimes_R N_i \to S \otimes_R M) =
\mathrm{im}(S \otimes_R (\bigcap_{i \in \iota} N_i) \to S \otimes_R M)$. -/
def IsIntersectionFlat (S : Type v) [AddCommGroup S] [_root_.Module R S] : Prop :=
  _root_.Module.Flat R S ∧
    ∀ ⦃M : Type u⦄ [AddCommGroup M] [_root_.Module R M] [_root_.Module.Finite R M]
      ⦃ι : Type u⦄ (N : ι → _root_.Submodule R M),
      (⨅ i : ι, LinearMap.range ((N i).subtype.lTensor S)) =
        LinearMap.range ((⨅ i : ι, N i).subtype.lTensor S)

/-- Over a commutative ring $R$, an $R$-module $S$ satisfies `PaperLib.Module.IsIntersectionFlat`
if and only if $S$ is flat over $R$ and $S \otimes_R -$ commutes with arbitrary submodule
intersections in every finitely generated $R$-module. -/
theorem isIntersectionFlat_iff (S : Type v) [AddCommGroup S] [_root_.Module R S] :
    IsIntersectionFlat R S ↔
      _root_.Module.Flat R S ∧
        ∀ ⦃M : Type u⦄ [AddCommGroup M] [_root_.Module R M] [_root_.Module.Finite R M]
          ⦃ι : Type u⦄ (N : ι → _root_.Submodule R M),
          (⨅ i : ι, LinearMap.range ((N i).subtype.lTensor S)) =
            LinearMap.range ((⨅ i : ι, N i).subtype.lTensor S) :=
  Iff.rfl

/-- Over a commutative ring $R$, an $R$-module $S$ is *weakly intersection-flat for ideals* if
$\bigcap_{i \in \iota} I_i S = (\bigcap_{i \in \iota} I_i) S$ for every family
$\{I_i\}_{i \in \iota}$ of ideals of $R$. -/
def IsWeaklyIntersectionFlatForIdeals (S : Type v) [AddCommGroup S] [_root_.Module R S] : Prop :=
  ∀ ⦃ι : Type u⦄ (I : ι → Ideal R),
    (⨅ i : ι, (I i • ⊤ : _root_.Submodule R S)) = ((⨅ i : ι, I i) • ⊤ : _root_.Submodule R S)

/-- Over a commutative ring $R$, an $R$-module $S$ satisfies
`PaperLib.Module.IsWeaklyIntersectionFlatForIdeals` if and only if
$\bigcap_{i \in \iota} I_i S = (\bigcap_{i \in \iota} I_i) S$ for every family of ideals of $R$. -/
theorem isWeaklyIntersectionFlatForIdeals_iff (S : Type v) [AddCommGroup S] [_root_.Module R S] :
    IsWeaklyIntersectionFlatForIdeals R S ↔
      ∀ ⦃ι : Type u⦄ (I : ι → Ideal R),
        (⨅ i : ι, (I i • ⊤ : _root_.Submodule R S)) =
          ((⨅ i : ι, I i) • ⊤ : _root_.Submodule R S) :=
  Iff.rfl

/-- Over a commutative ring $R$, the *Ohm–Rush content ideal*
$c_S(x) = \bigcap \{I \le R \mid x \in I S\}$ of an element $x$ in an $R$-module $S$. -/
def ohmRushContent {S : Type v} [AddCommGroup S] [_root_.Module R S] (x : S) : Ideal R :=
  ⨅ (I : Ideal R) (_ : x ∈ (I • ⊤ : _root_.Submodule R S)), I

/-- Definitional equality unfolding `PaperLib.Module.ohmRushContent`. -/
theorem ohmRushContent_def {S : Type v} [AddCommGroup S] [_root_.Module R S] (x : S) :
    ohmRushContent R x = ⨅ (I : Ideal R) (_ : x ∈ (I • ⊤ : _root_.Submodule R S)), I := by
  rfl

/-- Over a commutative ring $R$, an $R$-module $S$ is an *Ohm–Rush module* if $S$ is flat over $R$
(`Module.Flat`) and $x \in c_S(x) S$ (`PaperLib.Module.ohmRushContent`) for every $x \in S$. -/
def IsOhmRush (S : Type v) [AddCommGroup S] [_root_.Module R S] : Prop :=
  _root_.Module.Flat R S ∧ ∀ x : S, x ∈ (ohmRushContent R x • ⊤ : _root_.Submodule R S)

/-- Over a commutative ring $R$, an $R$-module $S$ satisfies `PaperLib.Module.IsOhmRush` if and
only if $S$ is flat over $R$ and $x \in c_S(x) S$ for every $x \in S$. -/
theorem isOhmRush_iff (S : Type v) [AddCommGroup S] [_root_.Module R S] :
    IsOhmRush R S ↔
      _root_.Module.Flat R S ∧ ∀ x : S, x ∈ (ohmRushContent R x • ⊤ : _root_.Submodule R S) :=
  Iff.rfl

/-- Over a commutative ring $R$, the Ohm–Rush content ideal `PaperLib.Module.ohmRushContent` of
$0 \in S$ is $\bot$. -/
@[simp, grind =]
theorem ohmRushContent_zero {S : Type v} [AddCommGroup S] [_root_.Module R S] :
    ohmRushContent R (0 : S) = ⊥ := by
  rw [eq_bot_iff, ohmRushContent_def]
  exact iInf₂_le (⊥ : Ideal R) (_root_.Submodule.zero_mem (⊥ • ⊤ : _root_.Submodule R S))

variable {R}

/-- Over a commutative ring $R$, an ideal $J \le R$ is contained in `PaperLib.Module.ohmRushContent`
of $x \in S$ if and only if $J \le I$ for every ideal $I \le R$ with $x \in I S$. -/
theorem le_ohmRushContent_iff {S : Type v} [AddCommGroup S] [_root_.Module R S]
    {J : Ideal R} {x : S} :
    J ≤ ohmRushContent R x ↔ ∀ I : Ideal R, x ∈ (I • ⊤ : _root_.Submodule R S) → J ≤ I := by
  rw [ohmRushContent_def]
  exact le_iInf₂_iff

/-- Over a commutative ring $R$, an element $a \in R$ lies in `PaperLib.Module.ohmRushContent` of
$x \in S$ if and only if $a \in I$ for every ideal $I \le R$ with $x \in I S$. -/
theorem mem_ohmRushContent_iff {S : Type v} [AddCommGroup S] [_root_.Module R S]
    {a : R} {x : S} :
    a ∈ ohmRushContent R x ↔ ∀ I : Ideal R, x ∈ (I • ⊤ : _root_.Submodule R S) → a ∈ I := by
  rw [ohmRushContent_def]
  simp only [_root_.Submodule.mem_iInf]

/-- Over a commutative ring $R$, if $x \in I S$ for an ideal $I \le R$, then
`PaperLib.Module.ohmRushContent` of $x$ is contained in $I$. -/
theorem ohmRushContent_le {S : Type v} [AddCommGroup S] [_root_.Module R S] {x : S} {I : Ideal R}
    (hx : x ∈ (I • ⊤ : _root_.Submodule R S)) : ohmRushContent R x ≤ I :=
  le_ohmRushContent_iff.mp le_rfl I hx

end Module

private lemma map_smul_top_linearEquiv {R S T : Type*} [CommRing R]
    [AddCommGroup S] [_root_.Module R S] [AddCommGroup T] [_root_.Module R T]
    (e : S ≃ₗ[R] T) (I : Ideal R) :
    _root_.Submodule.map e.toLinearMap (I • ⊤ : _root_.Submodule R S) =
      (I • ⊤ : _root_.Submodule R T) := by
  rw [_root_.Submodule.map_smul'', _root_.Submodule.map_top, _root_.LinearEquiv.range]

private lemma map_iInf_linearEquiv {R M N : Type*} [CommRing R]
    [AddCommGroup M] [_root_.Module R M] [AddCommGroup N] [_root_.Module R N]
    (e : M ≃ₗ[R] N) {ι : Type*} (P : ι → _root_.Submodule R M) :
    _root_.Submodule.map e.toLinearMap (⨅ i : ι, P i) =
      ⨅ i : ι, _root_.Submodule.map e.toLinearMap (P i) :=
  map_iInf (_root_.Submodule.orderIsoMapComap e) P

private lemma map_rTensor_range_lTensor {R : Type u} [CommRing R] {S : Type v} {T : Type*}
    [AddCommGroup S] [_root_.Module R S] [AddCommGroup T] [_root_.Module R T]
    (e : S ≃ₗ[R] T) {M : Type*} [AddCommGroup M] [_root_.Module R M] (P : _root_.Submodule R M) :
    _root_.Submodule.map (e.rTensor M).toLinearMap (LinearMap.range (P.subtype.lTensor S)) =
      LinearMap.range (P.subtype.lTensor T) := by
  ext z
  simp only [_root_.Submodule.mem_map, LinearMap.mem_range, _root_.LinearEquiv.coe_rTensor]
  refine ⟨fun ⟨y, ⟨w, hw⟩, hyz⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · refine ⟨e.toLinearMap.rTensor P w, ?_⟩
    rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
      ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hw, hyz]
  · refine ⟨e.symm.toLinearMap.rTensor M z, ⟨e.symm.toLinearMap.rTensor P u, ?_⟩, ?_⟩
    · rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor,
        ← LinearMap.rTensor_comp_lTensor, LinearMap.comp_apply, hu]
    · rw [← LinearMap.comp_apply, ← LinearMap.rTensor_comp, e.comp_symm, LinearMap.rTensor_id,
        LinearMap.id_apply]

namespace LinearEquiv

variable {R : Type u} [CommRing R]

/-- Over a commutative ring $R$, any $R$-linear equivalence $e : S \simeq_R T$ preserves the
Ohm–Rush content ideal `PaperLib.Module.ohmRushContent` of every element $x \in S$. -/
@[simp]
theorem ohmRushContent_apply {S : Type v} {T : Type*}
    [AddCommGroup S] [_root_.Module R S] [AddCommGroup T] [_root_.Module R T]
    (e : S ≃ₗ[R] T) (x : S) :
    Module.ohmRushContent R (e x) = Module.ohmRushContent R x := by
  have hmem : ∀ I : Ideal R,
      e x ∈ (I • ⊤ : _root_.Submodule R T) ↔ x ∈ (I • ⊤ : _root_.Submodule R S) := by
    intro I
    rw [← map_smul_top_linearEquiv e I]
    exact ⟨fun ⟨y, hy, hye⟩ ↦ e.injective hye ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  simp only [Module.ohmRushContent_def, hmem]

end LinearEquiv

private lemma isIntersectionFlat_of_linearEquiv {R : Type u} [CommRing R] {S : Type v} {T : Type*}
    [AddCommGroup S] [_root_.Module R S] [AddCommGroup T] [_root_.Module R T]
    (e : S ≃ₗ[R] T) (hS : Module.IsIntersectionFlat R S) : Module.IsIntersectionFlat R T := by
  have : _root_.Module.Flat R S := hS.1
  refine ⟨_root_.Module.Flat.of_linearEquiv e.symm, fun M _ _ _ ι N ↦ ?_⟩
  have h1 := congr_arg (_root_.Submodule.map (e.rTensor M).toLinearMap) (hS.2 N)
  rw [map_iInf_linearEquiv (e.rTensor M), map_rTensor_range_lTensor e] at h1
  simpa only [map_rTensor_range_lTensor e] using h1

private lemma isWeaklyIntersectionFlatForIdeals_of_linearEquiv {R : Type u} [CommRing R]
    {S : Type v} {T : Type*} [AddCommGroup S] [_root_.Module R S]
    [AddCommGroup T] [_root_.Module R T]
    (e : S ≃ₗ[R] T) (hS : Module.IsWeaklyIntersectionFlatForIdeals R S) :
    Module.IsWeaklyIntersectionFlatForIdeals R T := by
  intro ι I
  have h1 := congr_arg (_root_.Submodule.map e.toLinearMap) (hS I)
  rw [map_iInf_linearEquiv e, map_smul_top_linearEquiv e] at h1
  simpa only [map_smul_top_linearEquiv e] using h1

private lemma isOhmRush_of_linearEquiv {R : Type u} [CommRing R] {S : Type v} {T : Type*}
    [AddCommGroup S] [_root_.Module R S] [AddCommGroup T] [_root_.Module R T]
    (e : S ≃ₗ[R] T) (hS : Module.IsOhmRush R S) : Module.IsOhmRush R T := by
  have : _root_.Module.Flat R S := hS.1
  refine ⟨_root_.Module.Flat.of_linearEquiv e.symm, fun y ↦ ?_⟩
  have hy : e (e.symm y) = y := e.apply_symm_apply y
  have hmem : e (e.symm y) ∈ _root_.Submodule.map e.toLinearMap
      (Module.ohmRushContent R (e.symm y) • ⊤ : _root_.Submodule R S) :=
    ⟨e.symm y, hS.2 (e.symm y), rfl⟩
  rw [map_smul_top_linearEquiv e, ← LinearEquiv.ohmRushContent_apply e (e.symm y), hy] at hmem
  exact hmem

namespace LinearEquiv

variable {R : Type u} [CommRing R]

/-- Over a commutative ring $R$, intersection flatness (`PaperLib.Module.IsIntersectionFlat`) is
invariant under any $R$-linear equivalence $e : S \simeq_R T$. -/
theorem isIntersectionFlat_iff {S : Type v} {T : Type*}
    [AddCommGroup S] [_root_.Module R S] [AddCommGroup T] [_root_.Module R T] (e : S ≃ₗ[R] T) :
    Module.IsIntersectionFlat R S ↔ Module.IsIntersectionFlat R T :=
  ⟨isIntersectionFlat_of_linearEquiv e, isIntersectionFlat_of_linearEquiv e.symm⟩

/-- Over a commutative ring $R$, weak intersection flatness for ideals
(`PaperLib.Module.IsWeaklyIntersectionFlatForIdeals`) is invariant under any $R$-linear equivalence
$e : S \simeq_R T$. -/
theorem isWeaklyIntersectionFlatForIdeals_iff {S : Type v} {T : Type*}
    [AddCommGroup S] [_root_.Module R S] [AddCommGroup T] [_root_.Module R T] (e : S ≃ₗ[R] T) :
    Module.IsWeaklyIntersectionFlatForIdeals R S ↔ Module.IsWeaklyIntersectionFlatForIdeals R T :=
  ⟨isWeaklyIntersectionFlatForIdeals_of_linearEquiv e,
    isWeaklyIntersectionFlatForIdeals_of_linearEquiv e.symm⟩

/-- Over a commutative ring $R$, the Ohm–Rush property (`PaperLib.Module.IsOhmRush`) is invariant
under any $R$-linear equivalence $e : S \simeq_R T$. -/
theorem isOhmRush_iff {S : Type v} {T : Type*}
    [AddCommGroup S] [_root_.Module R S] [AddCommGroup T] [_root_.Module R T] (e : S ≃ₗ[R] T) :
    Module.IsOhmRush R S ↔ Module.IsOhmRush R T :=
  ⟨isOhmRush_of_linearEquiv e, isOhmRush_of_linearEquiv e.symm⟩

end LinearEquiv

namespace Module

variable {R : Type u} [CommRing R]

/-- Over a commutative ring $R$, every intersection-flat $R$-module
(`PaperLib.Module.IsIntersectionFlat`) is flat over $R$ (`Module.Flat`). -/
theorem IsIntersectionFlat.flat {S : Type v} [AddCommGroup S] [_root_.Module R S]
    (hS : IsIntersectionFlat R S) : _root_.Module.Flat R S :=
  hS.1

/-- Over a commutative ring $R$, intersection flatness (`PaperLib.Module.IsIntersectionFlat`)
commutes `S ⊗_R -` with arbitrary submodule intersections in every finitely generated $R$-module. -/
theorem IsIntersectionFlat.iInf_range_lTensor_subtype {S : Type v}
    [AddCommGroup S] [_root_.Module R S] (hS : IsIntersectionFlat R S)
    {M : Type u} [AddCommGroup M] [_root_.Module R M] [_root_.Module.Finite R M]
    {ι : Type u} (N : ι → _root_.Submodule R M) :
    (⨅ i : ι, LinearMap.range ((N i).subtype.lTensor S)) =
      LinearMap.range ((⨅ i : ι, N i).subtype.lTensor S) :=
  hS.2 N

/-- Over a commutative ring $R$, weak intersection flatness for ideals
(`PaperLib.Module.IsWeaklyIntersectionFlatForIdeals`) commutes ideal scalar multiplication on $S$
with arbitrary intersections of ideals of $R$. -/
theorem IsWeaklyIntersectionFlatForIdeals.iInf_smul_top {S : Type v}
    [AddCommGroup S] [_root_.Module R S] (hS : IsWeaklyIntersectionFlatForIdeals R S)
    {ι : Type u} (I : ι → Ideal R) :
    (⨅ i : ι, (I i • ⊤ : _root_.Submodule R S)) = ((⨅ i : ι, I i) • ⊤ : _root_.Submodule R S) :=
  hS I

/-- Over a commutative ring $R$, every Ohm–Rush $R$-module (`PaperLib.Module.IsOhmRush`) is flat
over $R$ (`Module.Flat`). -/
theorem IsOhmRush.flat {S : Type v} [AddCommGroup S] [_root_.Module R S] (hS : IsOhmRush R S) :
    _root_.Module.Flat R S :=
  hS.1

/-- Over a commutative ring $R$, every element $x$ of an Ohm–Rush $R$-module $S$
(`PaperLib.Module.IsOhmRush`) lies in $c_S(x) S$. -/
theorem IsOhmRush.mem_ohmRushContent_smul_top {S : Type v} [AddCommGroup S] [_root_.Module R S]
    (hS : IsOhmRush R S) (x : S) : x ∈ (ohmRushContent R x • ⊤ : _root_.Submodule R S) :=
  hS.2 x

/-- Over a commutative ring $R$, under the canonical right identity equivalence
$S \otimes_R R \simeq_R S$, the image of $S \otimes_R I \to S \otimes_R R$ equals $I S$ for every
ideal $I \le R$. -/
theorem map_rid_range_lTensor_subtype (I : Ideal R) (S : Type v)
    [AddCommGroup S] [_root_.Module R S] :
    _root_.Submodule.map (TensorProduct.rid R S).toLinearMap
        (LinearMap.range (I.subtype.lTensor S)) =
      (I • ⊤ : _root_.Submodule R S) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    refine TensorProduct.inductionOn
      (motive := fun w ↦
        (TensorProduct.rid R S) (I.subtype.lTensor S w) ∈ (I • ⊤ : _root_.Submodule R S))
      w (fun s a ↦ ?_) (fun u v hu hv ↦ ?_)
    · rw [LinearMap.lTensor_tmul, _root_.Submodule.coe_subtype, TensorProduct.rid_tmul]
      exact _root_.Submodule.smul_mem_smul a.2 _root_.Submodule.mem_top
    · rw [map_add, map_add]
      exact _root_.Submodule.add_mem _ hu hv
  · rw [_root_.Submodule.smul_le]
    intro r hr s _
    exact ⟨s ⊗ₜ[R] r, ⟨s ⊗ₜ[R] ⟨r, hr⟩, rfl⟩, TensorProduct.rid_tmul s r⟩

/-- Over a commutative ring $R$, every intersection-flat $R$-module
(`PaperLib.Module.IsIntersectionFlat`) is weakly intersection-flat for ideals
(`PaperLib.Module.IsWeaklyIntersectionFlatForIdeals`). -/
theorem IsIntersectionFlat.isWeaklyIntersectionFlatForIdeals {S : Type v}
    [AddCommGroup S] [_root_.Module R S] (hS : IsIntersectionFlat R S) :
    IsWeaklyIntersectionFlatForIdeals R S := by
  intro ι I
  have h1 := congr_arg (_root_.Submodule.map (TensorProduct.rid R S).toLinearMap) (hS.2 I)
  rw [map_iInf_linearEquiv (TensorProduct.rid R S), map_rid_range_lTensor_subtype] at h1
  simpa only [map_rid_range_lTensor_subtype] using h1

/-- Over a commutative ring $R$, if an $R$-module $S$ satisfies
`PaperLib.Module.IsWeaklyIntersectionFlatForIdeals`, then every element $x \in S$ belongs to
$c_S(x) S$ (`PaperLib.Module.ohmRushContent`). -/
theorem IsWeaklyIntersectionFlatForIdeals.mem_ohmRushContent_smul_top {S : Type v}
    [AddCommGroup S] [_root_.Module R S] (hS : IsWeaklyIntersectionFlatForIdeals R S) (x : S) :
    x ∈ (ohmRushContent R x • ⊤ : _root_.Submodule R S) := by
  let ι := {I : Ideal R // x ∈ (I • ⊤ : _root_.Submodule R S)}
  have hmem : x ∈ (⨅ j : ι, (j.1 • ⊤ : _root_.Submodule R S)) :=
    (_root_.Submodule.mem_iInf _).mpr fun j ↦ j.2
  rw [hS (fun j : ι ↦ j.1)] at hmem
  have heq : (⨅ j : ι, j.1) = ohmRushContent R x := by
    rw [ohmRushContent_def, iInf_subtype]
  rwa [heq] at hmem

/-- Over a commutative ring $R$, an $R$-module $S$ (not assumed flat) satisfies
`PaperLib.Module.IsWeaklyIntersectionFlatForIdeals` if and only if every element $x \in S$ belongs
to $c_S(x) S$ (`PaperLib.Module.ohmRushContent`). -/
theorem isWeaklyIntersectionFlatForIdeals_iff_forall_mem_ohmRushContent_smul_top (S : Type v)
    [AddCommGroup S] [_root_.Module R S] :
    IsWeaklyIntersectionFlatForIdeals R S ↔
      ∀ x : S, x ∈ (ohmRushContent R x • ⊤ : _root_.Submodule R S) := by
  refine ⟨fun hS ↦ hS.mem_ohmRushContent_smul_top, fun h ι I ↦ ?_⟩
  refine le_antisymm ?_ (le_iInf fun i ↦ _root_.Submodule.smul_mono (iInf_le I i) le_rfl)
  intro x hx
  rw [_root_.Submodule.mem_iInf] at hx
  have hle : ohmRushContent R x ≤ ⨅ i : ι, I i :=
    le_iInf fun i ↦ ohmRushContent_le (hx i)
  exact _root_.Submodule.smul_mono hle le_rfl (h x)

/-- Over a commutative ring $R$, every flat $R$-module (`Module.Flat`) satisfying
`PaperLib.Module.IsWeaklyIntersectionFlatForIdeals` is an Ohm–Rush module
(`PaperLib.Module.IsOhmRush`). -/
theorem IsWeaklyIntersectionFlatForIdeals.isOhmRush {S : Type v}
    [AddCommGroup S] [_root_.Module R S] [_root_.Module.Flat R S]
    (hS : IsWeaklyIntersectionFlatForIdeals R S) :
    IsOhmRush R S :=
  ⟨inferInstance, hS.mem_ohmRushContent_smul_top⟩

/-- Over a commutative ring $R$, every Ohm–Rush $R$-module (`PaperLib.Module.IsOhmRush`) satisfies
`PaperLib.Module.IsWeaklyIntersectionFlatForIdeals`. -/
theorem IsOhmRush.isWeaklyIntersectionFlatForIdeals {S : Type v}
    [AddCommGroup S] [_root_.Module R S] (hS : IsOhmRush R S) :
    IsWeaklyIntersectionFlatForIdeals R S :=
  (isWeaklyIntersectionFlatForIdeals_iff_forall_mem_ohmRushContent_smul_top S).mpr hS.2

/-- Over a commutative ring $R$, for any flat $R$-module $S$ (`Module.Flat`),
`PaperLib.Module.IsWeaklyIntersectionFlatForIdeals` is equivalent to `PaperLib.Module.IsOhmRush`. -/
theorem isWeaklyIntersectionFlatForIdeals_iff_isOhmRush (S : Type v)
    [AddCommGroup S] [_root_.Module R S] [_root_.Module.Flat R S] :
    IsWeaklyIntersectionFlatForIdeals R S ↔ IsOhmRush R S :=
  ⟨IsWeaklyIntersectionFlatForIdeals.isOhmRush, IsOhmRush.isWeaklyIntersectionFlatForIdeals⟩

/-- Over a commutative ring $R$, every intersection-flat $R$-module
(`PaperLib.Module.IsIntersectionFlat`) is an Ohm–Rush module (`PaperLib.Module.IsOhmRush`). -/
theorem IsIntersectionFlat.isOhmRush {S : Type v} [AddCommGroup S] [_root_.Module R S]
    (hS : IsIntersectionFlat R S) : IsOhmRush R S :=
  have : _root_.Module.Flat R S := hS.flat
  hS.isWeaklyIntersectionFlatForIdeals.isOhmRush

end Module

variable {R : Type u} [CommRing R]

private lemma iInf_pow_eq_bot_of_isHausdorff_self {I : Ideal R} (hI : _root_.IsHausdorff I R) :
    (⨅ n : ℕ, I ^ n) = ⊥ := by
  have hbot : (⨅ n : ℕ, (I ^ n • ⊤ : _root_.Submodule R R)) = ⊥ :=
    (_root_.Submodule.iInf_pow_smul_top_eq_bot_iff_isHausdorff I R).mpr hI
  have hsmul : ∀ n : ℕ, (I ^ n • ⊤ : _root_.Submodule R R) = I ^ n := fun n ↦ by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  simpa only [hsmul] using hbot

namespace IsHausdorff

/-- Over a commutative ring $R$, if an $R$-module $S$ satisfies
`PaperLib.Module.IsWeaklyIntersectionFlatForIdeals` and an ideal $I \le R$ satisfies
$\bigcap_{n \in \mathbb{N}} I^n = \bot$, then $S$ satisfies `IsHausdorff` for $I$. -/
theorem of_isWeaklyIntersectionFlatForIdeals {I : Ideal R}
    {S : Type v} [AddCommGroup S] [_root_.Module R S]
    (hS : Module.IsWeaklyIntersectionFlatForIdeals R S) (hI : (⨅ n : ℕ, I ^ n) = ⊥) :
    _root_.IsHausdorff I S := by
  rw [← _root_.Submodule.iInf_pow_smul_top_eq_bot_iff_isHausdorff]
  have hup : (⨅ n : ℕ, (I ^ n • ⊤ : _root_.Submodule R S)) =
      ((⨅ n : ℕ, I ^ n) • ⊤ : _root_.Submodule R S) := by
    refine le_antisymm ?_ (le_iInf fun n ↦ _root_.Submodule.smul_mono (iInf_le _ n) le_rfl)
    intro x hx
    rw [_root_.Submodule.mem_iInf] at hx
    have hle : Module.ohmRushContent R x ≤ ⨅ n : ℕ, I ^ n :=
      le_iInf fun n ↦ Module.ohmRushContent_le (hx n)
    exact _root_.Submodule.smul_mono hle le_rfl (hS.mem_ohmRushContent_smul_top x)
  rw [hup, hI, _root_.Submodule.bot_smul]

/-- Over a Noetherian commutative ring $R$, if an $R$-module $S$ satisfies
`PaperLib.Module.IsWeaklyIntersectionFlatForIdeals` and $I \le J(R)$ is contained in
`Ring.jacobson`, then $S$ satisfies `IsHausdorff` for $I$. -/
theorem of_isWeaklyIntersectionFlatForIdeals_of_le_jacobson [IsNoetherianRing R]
    {I : Ideal R} {S : Type v} [AddCommGroup S] [_root_.Module R S]
    (hS : Module.IsWeaklyIntersectionFlatForIdeals R S) (hI : I ≤ Ring.jacobson R) :
    _root_.IsHausdorff I S :=
  of_isWeaklyIntersectionFlatForIdeals hS
    (iInf_pow_eq_bot_of_isHausdorff_self (_root_.IsHausdorff.of_le_jacobson I R hI))

/-- Over a Noetherian local ring $R$, if an $R$-module $S$ satisfies
`PaperLib.Module.IsWeaklyIntersectionFlatForIdeals` and $I \neq \top$ is a proper ideal of $R$, then
$S$ satisfies `IsHausdorff` for $I$. -/
theorem of_isWeaklyIntersectionFlatForIdeals_of_isLocalRing [IsNoetherianRing R] [IsLocalRing R]
    {I : Ideal R} {S : Type v} [AddCommGroup S] [_root_.Module R S]
    (hS : Module.IsWeaklyIntersectionFlatForIdeals R S) (hI : I ≠ ⊤) :
    _root_.IsHausdorff I S :=
  of_isWeaklyIntersectionFlatForIdeals hS
    (iInf_pow_eq_bot_of_isHausdorff_self (_root_.IsHausdorff.of_isLocalRing I R hI))

end IsHausdorff

namespace Module.IsAdicallyIdealSeparated

/-- Over a commutative ring $R$, if $J \otimes_R S$ satisfies
`PaperLib.Module.IsWeaklyIntersectionFlatForIdeals` for every finitely generated ideal $J \le R$ and
$\bigcap_{n \in \mathbb{N}} I^n = \bot$, then $S$ satisfies `Module.IsAdicallyIdealSeparated` for
$I$. -/
theorem of_forall_fg_isWeaklyIntersectionFlatForIdeals {I : Ideal R}
    {S : Type v} [AddCommGroup S] [_root_.Module R S]
    (hS : ∀ ⦃J : Ideal R⦄, J.FG → Module.IsWeaklyIntersectionFlatForIdeals R (J ⊗[R] S))
    (hI : (⨅ n : ℕ, I ^ n) = ⊥) :
    _root_.Module.IsAdicallyIdealSeparated I S :=
  (_root_.Module.isAdicallyIdealSeparated_iff I S).mpr fun _ hJ ↦
    IsHausdorff.of_isWeaklyIntersectionFlatForIdeals (hS hJ) hI

/-- Over a commutative ring $R$, if a flat $R$-module $S$ (`Module.Flat`) satisfies
`PaperLib.Module.IsWeaklyIntersectionFlatForIdeals` and $\bigcap_{n \in \mathbb{N}} I^n = \bot$,
then $S$ satisfies `Module.IsAdicallyIdealSeparated` for $I$. -/
theorem of_isWeaklyIntersectionFlatForIdeals {I : Ideal R}
    {S : Type v} [AddCommGroup S] [_root_.Module R S] [_root_.Module.Flat R S]
    (hS : Module.IsWeaklyIntersectionFlatForIdeals R S) (hI : (⨅ n : ℕ, I ^ n) = ⊥) :
    _root_.Module.IsAdicallyIdealSeparated I S :=
  _root_.Module.IsAdicallyIdealSeparated.of_flat_of_isHausdorff
    (IsHausdorff.of_isWeaklyIntersectionFlatForIdeals hS hI)

/-- Over a Noetherian commutative ring $R$, if a flat $R$-module $S$ (`Module.Flat`) satisfies
`PaperLib.Module.IsWeaklyIntersectionFlatForIdeals` and $I \le J(R)$ is contained in
`Ring.jacobson`, then $S$ satisfies `Module.IsAdicallyIdealSeparated` for $I$. -/
theorem of_isWeaklyIntersectionFlatForIdeals_of_le_jacobson
    [IsNoetherianRing R] {I : Ideal R} {S : Type v} [AddCommGroup S] [_root_.Module R S]
    [_root_.Module.Flat R S] (hS : Module.IsWeaklyIntersectionFlatForIdeals R S)
    (hI : I ≤ Ring.jacobson R) :
    _root_.Module.IsAdicallyIdealSeparated I S :=
  _root_.Module.IsAdicallyIdealSeparated.of_flat_of_isHausdorff
    (IsHausdorff.of_isWeaklyIntersectionFlatForIdeals_of_le_jacobson hS hI)

/-- Over a Noetherian local ring $R$, if a flat $R$-module $S$ (`Module.Flat`) satisfies
`PaperLib.Module.IsWeaklyIntersectionFlatForIdeals` and $I \neq \top$ is a proper ideal of $R$, then
$S$ satisfies `Module.IsAdicallyIdealSeparated` for $I$. -/
theorem of_isWeaklyIntersectionFlatForIdeals_of_isLocalRing
    [IsNoetherianRing R] [IsLocalRing R] {I : Ideal R} {S : Type v} [AddCommGroup S]
    [_root_.Module R S] [_root_.Module.Flat R S]
    (hS : Module.IsWeaklyIntersectionFlatForIdeals R S) (hI : I ≠ ⊤) :
    _root_.Module.IsAdicallyIdealSeparated I S :=
  _root_.Module.IsAdicallyIdealSeparated.of_flat_of_isHausdorff
    (IsHausdorff.of_isWeaklyIntersectionFlatForIdeals_of_isLocalRing hS hI)

end Module.IsAdicallyIdealSeparated

end OhmRushAndAdicBridges

section ChevalleyCriterion

variable {R : Type u} [CommRing R]

namespace Submodule

/-- Over a commutative Artinian ring $R$ (`IsArtinianRing`), for every finitely generated $R$-module
$M$ and every indexed family $\{N_i\}_{i \in \iota}$ of submodules of $M$, there exists a finite
subset $F \subseteq \iota$ such that $\bigcap_{i \in F} N_i = \bigcap_{i \in \iota} N_i$. -/
theorem exists_finset_biInf_eq_iInf_of_isArtinianRing [IsArtinianRing R]
    {M : Type*} [AddCommGroup M] [_root_.Module R M] [_root_.Module.Finite R M]
    {ι : Type*} (N : ι → _root_.Submodule R M) :
    ∃ F : Finset ι, (⨅ i ∈ F, N i) = ⨅ i : ι, N i := by
  classical
  let S : Set (_root_.Submodule R M) := {Q | ∃ F : Finset ι, (⨅ i ∈ F, N i) = Q}
  have hne : S.Nonempty := ⟨⨅ i ∈ (∅ : Finset ι), N i, ∅, rfl⟩
  rcases IsArtinian.set_has_minimal S hne with ⟨Q, ⟨F, rfl⟩, hmin⟩
  refine ⟨F, le_antisymm ?_ (le_iInf₂ fun i _ ↦ iInf_le N i)⟩
  refine le_iInf fun j ↦ ?_
  have hmem : (⨅ i ∈ insert j F, N i) ∈ S := ⟨insert j F, rfl⟩
  have hle : (⨅ i ∈ insert j F, N i) ≤ ⨅ i ∈ F, N i :=
    le_iInf₂ fun i hi ↦ iInf₂_le i (Finset.mem_insert_of_mem hi)
  have heq : (⨅ i ∈ insert j F, N i) = ⨅ i ∈ F, N i :=
    eq_of_le_of_not_lt hle (hmin _ hmem)
  rw [← heq]
  exact iInf₂_le j (Finset.mem_insert_self j F)

end Submodule

namespace Module

/-- Over a commutative ring $R$, the canonical image $\mathrm{im}(S \otimes_R P \to S \otimes_R M)$
is monotone in the submodule $P \le M$. -/
theorem range_lTensor_subtype_mono {S : Type v} [AddCommGroup S] [_root_.Module R S]
    {M : Type*} [AddCommGroup M] [_root_.Module R M] {P Q : _root_.Submodule R M} (hPQ : P ≤ Q) :
    LinearMap.range (P.subtype.lTensor S) ≤ LinearMap.range (Q.subtype.lTensor S) := by
  rintro _ ⟨w, rfl⟩
  refine ⟨(_root_.Submodule.inclusion hPQ).lTensor S w, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, _root_.Submodule.subtype_comp_inclusion]

/-- Over a commutative ring $R$, for any flat $R$-module $S$ (`Module.Flat`) and submodules
$P, Q \le M$, $\mathrm{im}(S \otimes_R P \to S \otimes_R M) \cap
\mathrm{im}(S \otimes_R Q \to S \otimes_R M) =
\mathrm{im}(S \otimes_R (P \cap Q) \to S \otimes_R M)$. -/
theorem range_lTensor_subtype_inf (S : Type v) [AddCommGroup S] [_root_.Module R S]
    [_root_.Module.Flat R S] {M : Type*} [AddCommGroup M] [_root_.Module R M]
    (P Q : _root_.Submodule R M) :
    LinearMap.range (P.subtype.lTensor S) ⊓ LinearMap.range (Q.subtype.lTensor S) =
      LinearMap.range ((P ⊓ Q).subtype.lTensor S) := by
  refine le_antisymm ?_ (le_inf (range_lTensor_subtype_mono inf_le_left)
    (range_lTensor_subtype_mono inf_le_right))
  rintro z ⟨⟨w, rfl⟩, hzQ⟩
  -- Step 1: pass `hzQ` to the kernel of `Q.mkQ.lTensor S` via right exactness.
  rw [← lTensor_mkQ] at hzQ
  let ι : ↥(P ⊓ Q) →ₗ[R] ↥P := _root_.Submodule.inclusion inf_le_left
  let f : ↥P →ₗ[R] M ⧸ Q := Q.mkQ.comp P.subtype
  have hex_f : Function.Exact ι f.rangeRestrict := by
    intro x
    refine ⟨fun hx ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · have hfx : Q.mkQ (x : M) = 0 := congr_arg Subtype.val hx
      have hxQ : (x : M) ∈ Q := (_root_.Submodule.Quotient.mk_eq_zero Q).mp hfx
      exact ⟨⟨(x : M), x.2, hxQ⟩, rfl⟩
    · have hyx : (y : M) = (x : M) := congr_arg Subtype.val hy
      exact Subtype.ext (by
        dsimp [f]
        rw [← hyx]
        exact (_root_.Submodule.Quotient.mk_eq_zero Q).mpr y.2.2)
  -- Step 2: flatness preserves exactness of `0 → P ⊓ Q → P → im(f) → 0` and injectivity into `M/Q`.
  have hex_S : Function.Exact (ι.lTensor S) (f.rangeRestrict.lTensor S) :=
    lTensor_exact S hex_f f.surjective_rangeRestrict
  have hinj_sub : Function.Injective ((LinearMap.range f).subtype.lTensor S) :=
    _root_.Module.Flat.lTensor_preserves_injective_linearMap (LinearMap.range f).subtype
      Subtype.val_injective
  have hfw : (LinearMap.range f).subtype.lTensor S (f.rangeRestrict.lTensor S w) = 0 := by
    rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, LinearMap.subtype_comp_rangeRestrict]
    dsimp only [f]
    rw [LinearMap.lTensor_comp, LinearMap.comp_apply]
    exact hzQ
  have hfrw : f.rangeRestrict.lTensor S w = 0 :=
    hinj_sub (hfw.trans (map_zero _).symm)
  rcases (hex_S w).mp hfrw with ⟨u, rfl⟩
  refine ⟨u, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.lTensor_comp, _root_.Submodule.subtype_comp_inclusion]

/-- Over a commutative ring $R$, for any flat $R$-module $S$ (`Module.Flat`) and finite family
$\{N_i\}_{i \in F}$ of submodules of $M$,
$\bigcap_{i \in F} \mathrm{im}(S \otimes_R N_i \to S \otimes_R M) =
\mathrm{im}(S \otimes_R (\bigcap_{i \in F} N_i) \to S \otimes_R M)$. -/
theorem range_lTensor_subtype_biInf_finset (S : Type v) [AddCommGroup S] [_root_.Module R S]
    [_root_.Module.Flat R S] {M : Type*} [AddCommGroup M] [_root_.Module R M] {ι : Type*}
    (N : ι → _root_.Submodule R M) (F : Finset ι) :
    (⨅ i ∈ F, LinearMap.range ((N i).subtype.lTensor S)) =
      LinearMap.range ((⨅ i ∈ F, N i).subtype.lTensor S) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iInf_of_empty, iInf_top]
    have htop : LinearMap.range ((⨅ i ∈ (∅ : Finset ι), N i).subtype.lTensor S) =
        LinearMap.range ((⊤ : _root_.Submodule R M).subtype.lTensor S) := by
      have heq : (⨅ i ∈ (∅ : Finset ι), N i) = ⊤ := by simp
      exact le_antisymm (range_lTensor_subtype_mono heq.le) (range_lTensor_subtype_mono heq.ge)
    rw [htop, eq_comm, _root_.Submodule.eq_top_iff']
    intro z
    refine ⟨_root_.Submodule.topEquiv.symm.toLinearMap.lTensor S z, ?_⟩
    have hcomp :
        (⊤ : _root_.Submodule R M).subtype.comp _root_.Submodule.topEquiv.symm.toLinearMap =
          LinearMap.id :=
      LinearMap.ext fun _ ↦ rfl
    calc
      (⊤ : _root_.Submodule R M).subtype.lTensor S
          (_root_.Submodule.topEquiv.symm.toLinearMap.lTensor S z)
        = ((⊤ : _root_.Submodule R M).subtype.comp
            _root_.Submodule.topEquiv.symm.toLinearMap).lTensor S z := by
          rw [LinearMap.lTensor_comp, LinearMap.comp_apply]
      _ = z := by rw [hcomp, LinearMap.lTensor_id, LinearMap.id_apply]
  | @insert a F _ ih =>
    simp only [Finset.mem_insert, iInf_or, iInf_inf_eq, iInf_iInf_eq_left]
    rw [ih, range_lTensor_subtype_inf]
    have heq : N a ⊓ (⨅ i ∈ F, N i) = ⨅ i ∈ insert a F, N i := by
      simp [Finset.mem_insert, iInf_or, iInf_inf_eq]
    exact le_antisymm (range_lTensor_subtype_mono heq.le) (range_lTensor_subtype_mono heq.ge)

/-- Over a commutative ring $R$, if a flat $R$-module $S$ (`Module.Flat`) satisfies
`Module.IsAdicallyModuleSeparated` for an ideal $\mathfrak{m} \le R$ and Chevalley's topological
approximation property holds for every finitely generated $R$-module $M$ and family
$\{N_i\}_{i \in \iota}$ of submodules of $M$, then $S$ satisfies
`PaperLib.Module.IsIntersectionFlat`. -/
theorem IsIntersectionFlat.of_flat_of_chevalley {S : Type v} [AddCommGroup S] [_root_.Module R S]
    [_root_.Module.Flat R S] (m : Ideal R) (hsep : _root_.Module.IsAdicallyModuleSeparated m S)
    (hchev : ∀ (M : Type u) [AddCommGroup M] [_root_.Module R M] [_root_.Module.Finite R M]
      (ι : Type u) (N : ι → _root_.Submodule R M) (n : ℕ),
      ∃ F : Finset ι, (⨅ i ∈ F, N i) ≤ (⨅ i : ι, N i) ⊔ (m ^ n • ⊤ : _root_.Submodule R M)) :
    IsIntersectionFlat R S := by
  refine ⟨inferInstance, fun M _ _ _ ι N ↦ le_antisymm ?_
    (le_iInf fun i ↦ range_lTensor_subtype_mono (iInf_le N i))⟩
  let K : _root_.Submodule R M := ⨅ i : ι, N i
  -- Step 1: reduce membership in `im(S ⊗ K → S ⊗ M)` to vanishing in `S ⊗ (M / K)`.
  rw [← lTensor_mkQ]
  intro z hz
  rw [LinearMap.mem_ker]
  -- Step 2: show the image in `S ⊗ (M / K)` lies in `m ^ n • ⊤` for every `n`, then use
  -- `m`-adic Hausdorffness of `S ⊗ (M / K)`.
  have hsepQ : _root_.IsHausdorff m (S ⊗[R] (M ⧸ K)) :=
    (_root_.Module.isAdicallyModuleSeparated_iff m S).mp hsep (M ⧸ K)
  refine hsepQ.eq_zero_of_forall_mem_pow_smul_top fun n ↦ ?_
  rcases hchev M ι N n with ⟨F, hF⟩
  have hzF : z ∈ ⨅ i ∈ F, LinearMap.range ((N i).subtype.lTensor S) :=
    (_root_.Submodule.mem_iInf _).mpr fun i ↦ (_root_.Submodule.mem_iInf _).mpr fun _ ↦
      (_root_.Submodule.mem_iInf _).mp hz i
  rw [range_lTensor_subtype_biInf_finset] at hzF
  have hzK : z ∈ LinearMap.range ((K ⊔ (m ^ n • ⊤ : _root_.Submodule R M)).subtype.lTensor S) :=
    range_lTensor_subtype_mono hF hzF
  rcases hzK with ⟨w, rfl⟩
  refine TensorProduct.inductionOn
    (motive := fun w ↦ K.mkQ.lTensor S ((K ⊔ (m ^ n • ⊤)).subtype.lTensor S w) ∈
      (m ^ n • ⊤ : _root_.Submodule R (S ⊗[R] (M ⧸ K)))) w (fun s x ↦ ?_) (fun u v hu hv ↦ ?_)
  · rcases _root_.Submodule.mem_sup.mp x.2 with ⟨k, hk, y, hy, hky⟩
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, _root_.Submodule.coe_subtype]
    have hk0 : K.mkQ k = 0 := (_root_.Submodule.Quotient.mk_eq_zero K).mpr hk
    have hmk : K.mkQ (x : M) = K.mkQ y := by
      rw [← hky, map_add, hk0, zero_add]
    rw [hmk]
    have hyQ : K.mkQ y ∈ (m ^ n • ⊤ : _root_.Submodule R (M ⧸ K)) :=
      K.mkQ.map_mem_pow_smul_top hy
    exact (TensorProduct.mk R S (M ⧸ K) s).map_mem_pow_smul_top hyQ
  · rw [map_add, map_add]
    exact _root_.Submodule.add_mem _ hu hv

/-- Every flat $R$-module (`Module.Flat`) over a commutative Artinian ring $R$ (`IsArtinianRing`)
is intersection-flat (`PaperLib.Module.IsIntersectionFlat`). -/
theorem IsIntersectionFlat.of_flat_of_isArtinianRing [IsArtinianRing R]
    (S : Type v) [AddCommGroup S] [_root_.Module R S] [_root_.Module.Flat R S] :
    IsIntersectionFlat R S := by
  refine IsIntersectionFlat.of_flat_of_chevalley (⊥ : Ideal R)
    (_root_.Module.isAdicallyModuleSeparated_bot S) fun M _ _ _ ι N _ ↦ ?_
  rcases Submodule.exists_finset_biInf_eq_iInf_of_isArtinianRing N with ⟨F, hF⟩
  exact ⟨F, hF.le.trans le_sup_left⟩

/-- Every flat $R$-module (`Module.Flat`) over a commutative Artinian ring $R$ (`IsArtinianRing`)
is an Ohm–Rush module (`PaperLib.Module.IsOhmRush`). -/
theorem IsOhmRush.of_flat_of_isArtinianRing [IsArtinianRing R]
    (S : Type v) [AddCommGroup S] [_root_.Module R S] [_root_.Module.Flat R S] :
    IsOhmRush R S :=
  (IsIntersectionFlat.of_flat_of_isArtinianRing S).isOhmRush

/-- Every flat $R$-module (`Module.Flat`) over a commutative Artinian ring $R$ (`IsArtinianRing`)
satisfies `PaperLib.Module.IsWeaklyIntersectionFlatForIdeals`. -/
theorem IsWeaklyIntersectionFlatForIdeals.of_flat_of_isArtinianRing [IsArtinianRing R]
    (S : Type v) [AddCommGroup S] [_root_.Module R S] [_root_.Module.Flat R S] :
    IsWeaklyIntersectionFlatForIdeals R S :=
  (IsIntersectionFlat.of_flat_of_isArtinianRing S).isWeaklyIntersectionFlatForIdeals

/-- Over a commutative ring $R$, under the canonical left identity equivalence
$R \otimes_R M \simeq_R M$, the canonical image of $R \otimes_R P \to R \otimes_R M$ equals $P$ for
every submodule $P \le M$. -/
theorem map_lid_range_lTensor_subtype {M : Type*} [AddCommGroup M] [_root_.Module R M]
    (P : _root_.Submodule R M) :
    _root_.Submodule.map (TensorProduct.lid R M).toLinearMap
        (LinearMap.range (P.subtype.lTensor R)) = P := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    refine TensorProduct.inductionOn
      (motive := fun w ↦ (TensorProduct.lid R M) (P.subtype.lTensor R w) ∈ P) w
      (fun r x ↦ ?_) (fun u v hu hv ↦ ?_)
    · rw [LinearMap.lTensor_tmul, _root_.Submodule.coe_subtype, TensorProduct.lid_tmul]
      exact P.smul_mem r x.2
    · rw [map_add, map_add]
      exact P.add_mem hu hv
  · intro x hx
    exact ⟨(1 : R) ⊗ₜ[R] x, ⟨(1 : R) ⊗ₜ[R] ⟨x, hx⟩, rfl⟩, by simp⟩

end Module

end ChevalleyCriterion

section ConcreteWitnesses

namespace Module

/-- Every commutative ring $R$ is intersection-flat (`PaperLib.Module.IsIntersectionFlat`) as a
module over itself. -/
theorem isIntersectionFlat_self (R : Type u) [CommRing R] : IsIntersectionFlat R R := by
  refine ⟨inferInstance, fun M _ _ _ ι N ↦ ?_⟩
  apply _root_.Submodule.map_injective_of_injective (TensorProduct.lid R M).injective
  rw [map_iInf_linearEquiv (TensorProduct.lid R M)]
  simp only [map_lid_range_lTensor_subtype]

/-- Every commutative ring $R$ satisfies `PaperLib.Module.IsWeaklyIntersectionFlatForIdeals` over
itself. -/
theorem isWeaklyIntersectionFlatForIdeals_self (R : Type u) [CommRing R] :
    IsWeaklyIntersectionFlatForIdeals R R :=
  (isIntersectionFlat_self R).isWeaklyIntersectionFlatForIdeals

/-- Every commutative ring $R$ is an Ohm–Rush module (`PaperLib.Module.IsOhmRush`) over itself. -/
theorem isOhmRush_self (R : Type u) [CommRing R] : IsOhmRush R R :=
  (isIntersectionFlat_self R).isOhmRush

/-- As a $\mathbb{Z}$-module, $\mathbb{Z}/2\mathbb{Z}$ is not flat (`Module.Flat`) over
$\mathbb{Z}$. -/
theorem not_flat_zmod_two : ¬ _root_.Module.Flat ℤ (ZMod 2) := by
  intro _
  have h := _root_.Module.Flat.isSMulRegular_of_nonZeroDivisors (M := ZMod 2)
    (mem_nonZeroDivisors_of_ne_zero (two_ne_zero : (2 : ℤ) ≠ 0))
  exact one_ne_zero (h (show (2 : ℤ) • (1 : ZMod 2) = (2 : ℤ) • 0 by decide))

/-- As a $\mathbb{Z}$-module, $\mathbb{Z}/2\mathbb{Z}$ does not satisfy
`PaperLib.Module.IsWeaklyIntersectionFlatForIdeals` over $\mathbb{Z}$. -/
theorem not_isWeaklyIntersectionFlatForIdeals_int_zmod_two :
    ¬ IsWeaklyIntersectionFlatForIdeals ℤ (ZMod 2) := by
  intro h
  have hI : (⨅ n : ℕ, Ideal.span {(3 : ℤ)} ^ n) = ⊥ := by
    refine iInf_pow_eq_bot_of_isHausdorff_self (_root_.IsHausdorff.of_isDomain _ ?_)
    rw [Ne, Ideal.eq_top_iff_one, Ideal.mem_span_singleton]
    decide
  have hsep : _root_.IsHausdorff (Ideal.span {(3 : ℤ)}) (ZMod 2) :=
    IsHausdorff.of_isWeaklyIntersectionFlatForIdeals h hI
  have h1 : (1 : ZMod 2) = 0 := by
    refine hsep.eq_zero_of_forall_mem_pow_smul_top fun n ↦ ?_
    rw [Ideal.span_singleton_pow]
    have hmem : (3 : ℤ) ^ n ∈ Ideal.span {(3 : ℤ) ^ n} := Ideal.mem_span_singleton_self _
    have hunit : ((3 : ℤ) ^ n) • (1 : ZMod 2) = (1 : ZMod 2) := by
      rw [zsmul_eq_mul, Int.cast_pow, Int.cast_ofNat]
      have h3 : (3 : ZMod 2) = 1 := by decide
      rw [h3, one_pow, mul_one]
    rw [← hunit]
    exact _root_.Submodule.smul_mem_smul hmem _root_.Submodule.mem_top
  exact (by decide : (1 : ZMod 2) ≠ 0) h1

/-- As a $\mathbb{Z}$-module, $\mathbb{Z}/2\mathbb{Z}$ is not an Ohm–Rush module
(`PaperLib.Module.IsOhmRush`) over $\mathbb{Z}$. -/
theorem not_isOhmRush_int_zmod_two : ¬ IsOhmRush ℤ (ZMod 2) :=
  fun h ↦ not_flat_zmod_two h.flat

/-- As a $\mathbb{Z}$-module, $\mathbb{Z}/2\mathbb{Z}$ is not intersection-flat
(`PaperLib.Module.IsIntersectionFlat`) over $\mathbb{Z}$. -/
theorem not_isIntersectionFlat_int_zmod_two : ¬ IsIntersectionFlat ℤ (ZMod 2) :=
  fun h ↦ not_isWeaklyIntersectionFlatForIdeals_int_zmod_two h.isWeaklyIntersectionFlatForIdeals

/-- Over $\mathbb{Z}$, every rational number $q \in \mathbb{Q}$ has Ohm–Rush content ideal
`PaperLib.Module.ohmRushContent` equal to $\bot$. -/
theorem ohmRushContent_int_rat_eq_bot (q : ℚ) : ohmRushContent ℤ q = ⊥ := by
  refine eq_bot_iff.mpr ?_
  rw [← iInf_pow_eq_bot_of_isHausdorff_self _root_.IsHausdorff.int_span_two]
  refine le_iInf fun n ↦ ohmRushContent_le ?_
  rw [Ideal.span_singleton_pow]
  have hmem : (2 : ℤ) ^ n ∈ Ideal.span {(2 : ℤ) ^ n} := Ideal.mem_span_singleton_self _
  have hne : ((2 : ℚ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  have hq : ((2 : ℤ) ^ n) • (q / (2 : ℚ) ^ n) = q := by
    rw [zsmul_eq_mul, Int.cast_pow, Int.cast_ofNat]
    exact mul_div_cancel₀ q hne
  rw [← hq]
  exact _root_.Submodule.smul_mem_smul hmem _root_.Submodule.mem_top

/-- As a $\mathbb{Z}$-module, $\mathbb{Q}$ is not an Ohm–Rush module (`PaperLib.Module.IsOhmRush`)
over $\mathbb{Z}$, even though $\mathbb{Q}$ is flat over $\mathbb{Z}$. -/
theorem not_isOhmRush_int_rat : ¬ IsOhmRush ℤ ℚ := by
  intro h
  have h1 := h.2 (1 : ℚ)
  rw [ohmRushContent_int_rat_eq_bot, _root_.Submodule.bot_smul, _root_.Submodule.mem_bot] at h1
  exact one_ne_zero h1

/-- As a $\mathbb{Z}$-module, $\mathbb{Q}$ does not satisfy
`PaperLib.Module.IsWeaklyIntersectionFlatForIdeals` over $\mathbb{Z}$. -/
theorem not_isWeaklyIntersectionFlatForIdeals_int_rat :
    ¬ IsWeaklyIntersectionFlatForIdeals ℤ ℚ :=
  fun h ↦ not_isOhmRush_int_rat h.isOhmRush

/-- As a $\mathbb{Z}$-module, $\mathbb{Q}$ is not intersection-flat
(`PaperLib.Module.IsIntersectionFlat`) over $\mathbb{Z}$, even though $\mathbb{Q}$ is flat over
$\mathbb{Z}$. -/
theorem not_isIntersectionFlat_int_rat : ¬ IsIntersectionFlat ℤ ℚ :=
  fun h ↦ not_isOhmRush_int_rat h.isOhmRush

end Module

end ConcreteWitnesses

end PaperLib
