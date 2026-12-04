module

public import PaperLib.AlgebraicGeometry.AbelianVariety.GL2Type
public import PaperLib.NumberTheory.ClassFieldHecke.ArtinLFunction
public import Mathlib.Analysis.Meromorphic.NormalForm
public import TauCeti.LinearAlgebra.Charpoly.Projective
public import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter
public import TauCeti.RepresentationTheory.Induction.Character

import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Rigidity
import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Cancellation
import TauCeti.RepresentationTheory.Induction.Brauer.Induction
import TauCeti.RepresentationTheory.Induction.Monomial

/-!
# Analytic Invertibility, Monomial Brauer Induction, and Product $\mathrm{GL}_2$-Type Varieties

Under standard Lean axioms, infrastructure for Sato–Tate equidistribution and potential
automorphy:

1. **Analytic invertibility** (`PaperLib.SatoTate.IsAnalyticallyInvertibleOn`,
   `IsAnalyticallyInvertible`): holomorphy on an open neighborhood of `{s | σ ≤ s.re}` with
   nonvanishing on `{s | σ ≤ s.re}`, algebraic/Brauer closure, horizontal shifts, `logDeriv`
   holomorphy, meromorphic normal-form cancellation, and bridges to abelian Artin/Hecke
   `L`-functions.
2. **Monomial Brauer induction** (`exists_monomial_brauer_decomposition`,
   `exists_monomial_brauer_decomposition_representation`): finite `ℤ`-linear combinations of
   characters induced from 1-dimensional characters of nilpotent (hence solvable) subgroups.
3. **Local Euler factors & Weyl shifts** (`eulerFactor`, `linearEulerFactor`): `det(1 - q⁻ˢ M)`
   via `Matrix.charpolyRev` and `LinearMap.projectiveCharpolyRev`, conjugation invariance,
   block-triangular multiplicativity, and `s ↦ s + ω / 2` Weyl shifts.
4. **Product-of-simple $\mathrm{GL}_2$-type abelian varieties**
   (`PaperLib.AlgebraicGeometry.AbelianVariety.IsProductGL2Type`, `IsPotentiallyProductGL2Type`):
   nonempty right-associated finite products of simple $\mathrm{GL}_2$-type factors up to isogeny,
   isogeny invariance, binary-product closure, elliptic-curve inclusion, and scheme witnesses.

## Main definitions

* `PaperLib.SatoTate.IsAnalyticallyInvertibleOn`, `PaperLib.SatoTate.IsAnalyticallyInvertible`:
  analyticity and nonvanishing on a closed right half-plane `{s : ℂ | σ ≤ s.re}` (resp. `σ = 1`).
* `PaperLib.SatoTate.eulerFactor`, `PaperLib.SatoTate.linearEulerFactor`:
  local Euler polynomial factors `det(1 - q⁻ˢ M)` and `det(1 - q⁻ˢ f)`.
* `PaperLib.AlgebraicGeometry.AbelianVariety.IsProductGL2Type`,
  `PaperLib.AlgebraicGeometry.AbelianVariety.IsPotentiallyProductGL2Type`:
  abelian varieties isogenous (resp. potentially isogenous) to nonempty finite products of simple
  $\mathrm{GL}_2$-type factors.

## Main results

* `PaperLib.SatoTate`: `IsAnalyticallyInvertibleOn.mul`/`.inv`/`.div`/`.pow`/`.zpow`/
  `.comp_add_right`, `isAnalyticallyInvertibleOn_finsetProd`,
  `isAnalyticallyInvertibleOn_finsetProd_zpow`,
  `IsAnalyticallyInvertibleOn.exists_isOpen_analyticOnNhd_logDeriv`,
  `IsAnalyticallyInvertibleOn.and_of_mul_of_meromorphicNFOn`,
  `isAnalyticallyInvertible_continuedLFunctionOfWeight_galoisCharacterUnitaryWeight`,
  `isAnalyticallyInvertible_continuedLFunctionOfWeight_rayClassCharacter`,
  `exists_monomial_brauer_decomposition`, `eulerFactor_smul_rpow_neg_half`,
  `linearEulerFactor_smul_rpow_neg_half`.
* `PaperLib.AlgebraicGeometry.AbelianVariety`: `IsGL2Type.isProductGL2Type_of_isSimple`,
  `AreIsogenous.baseChange`, `AreIsogenous.isProductGL2Type`, `IsProductGL2Type.prod`,
  `isProductGL2Type_toAbelianVariety`, `exists_elliptic_isProductGL2Type_rat`.

## References

* J.-P. Serre, *Abelian $l$-Adic Representations and Elliptic Curves*, W. A. Benjamin (1968).
* J.-P. Serre, *Linear Representations of Finite Groups*, Springer (1977),
  DOI: 10.1007/978-1-4684-9458-7.
* R. Taylor, *Galois representations associated to Siegel modular forms of low weight*,
  Duke Math. J. 63 (1991), 281–332, DOI: 10.1215/s0012-7094-91-06312-x.
* R. Taylor, *Automorphy for some $l$-adic lifts of automorphic mod $l$ Galois representations II*,
  Publ. Math. IHÉS 108 (2008), 183–239, DOI: 10.1007/s10240-008-0015-2.
* F. Fité, K. S. Kedlaya, V. Rotger, A. V. Sutherland, *Sato–Tate distributions and Galois
  endomorphism modules in genus 2*, Compos. Math. 148 (2012), 1390–1442,
  DOI: 10.1112/s0010437x12000279.
-/

public section

open Complex Filter Topology

namespace PaperLib.SatoTate
open TauCeti

/-! ### Part 1: Analytic Invertibility on Closed Half-Planes -/

section AnalyticInvertibility

/-- A function `L : ℂ → ℂ` is **analytically invertible on `{s : ℂ | σ ≤ s.re}`** if there exists
an open neighborhood `U` of `{s : ℂ | σ ≤ s.re}` on which `L` is analytic and `L` vanishes nowhere
on `{s : ℂ | σ ≤ s.re}`. -/
def IsAnalyticallyInvertibleOn (σ : ℝ) (L : ℂ → ℂ) : Prop :=
  ∃ U : Set ℂ, IsOpen U ∧ {s : ℂ | σ ≤ s.re} ⊆ U ∧ AnalyticOnNhd ℂ L U ∧
    ∀ s : ℂ, σ ≤ s.re → L s ≠ 0

/-- Definitional equality for `IsAnalyticallyInvertibleOn`. -/
theorem isAnalyticallyInvertibleOn_def (σ : ℝ) (L : ℂ → ℂ) :
    IsAnalyticallyInvertibleOn σ L =
      (∃ U : Set ℂ, IsOpen U ∧ {s : ℂ | σ ≤ s.re} ⊆ U ∧ AnalyticOnNhd ℂ L U ∧
        ∀ s : ℂ, σ ≤ s.re → L s ≠ 0) := by rw [IsAnalyticallyInvertibleOn]

@[grind =]
theorem isAnalyticallyInvertibleOn_iff (σ : ℝ) (L : ℂ → ℂ) :
    IsAnalyticallyInvertibleOn σ L ↔
      ∃ U : Set ℂ, IsOpen U ∧ {s : ℂ | σ ≤ s.re} ⊆ U ∧ AnalyticOnNhd ℂ L U ∧
        ∀ s : ℂ, σ ≤ s.re → L s ≠ 0 := Iff.rfl

/-- Analytic invertibility on `{s : ℂ | 1 ≤ s.re}`. -/
abbrev IsAnalyticallyInvertible (L : ℂ → ℂ) : Prop := IsAnalyticallyInvertibleOn 1 L

/-- Definitional expansion of `IsAnalyticallyInvertible`. -/
theorem isAnalyticallyInvertible_def (L : ℂ → ℂ) :
    IsAnalyticallyInvertible L = IsAnalyticallyInvertibleOn 1 L := rfl

/-- Pointwise characterization: `L` is analytically invertible on `{s | σ ≤ s.re}` iff `L` is
analytic and nonzero at every `s` with `σ ≤ s.re`. -/
theorem isAnalyticallyInvertibleOn_iff_forall_analyticAt {σ : ℝ} {L : ℂ → ℂ} :
    IsAnalyticallyInvertibleOn σ L ↔ ∀ s : ℂ, σ ≤ s.re → AnalyticAt ℂ L s ∧ L s ≠ 0 :=
  ⟨fun ⟨_, _, hsub, hana, hne⟩ s hs ↦ ⟨hana s (hsub hs), hne s hs⟩,
   fun h ↦ ⟨{z : ℂ | AnalyticAt ℂ L z},
     isOpen_iff_mem_nhds.mpr fun _ hz ↦ hz.eventually_analyticAt,
     fun s hs ↦ (h s hs).1, fun _ hz ↦ hz, fun s hs ↦ (h s hs).2⟩⟩

theorem IsAnalyticallyInvertibleOn.analyticAt {σ : ℝ} {L : ℂ → ℂ}
    (hL : IsAnalyticallyInvertibleOn σ L) {s : ℂ} (hs : σ ≤ s.re) : AnalyticAt ℂ L s :=
  (isAnalyticallyInvertibleOn_iff_forall_analyticAt.mp hL s hs).1

theorem IsAnalyticallyInvertibleOn.ne_zero {σ : ℝ} {L : ℂ → ℂ}
    (hL : IsAnalyticallyInvertibleOn σ L) {s : ℂ} (hs : σ ≤ s.re) : L s ≠ 0 :=
  (isAnalyticallyInvertibleOn_iff_forall_analyticAt.mp hL s hs).2

theorem IsAnalyticallyInvertibleOn.continuousOn {σ : ℝ} {L : ℂ → ℂ}
    (hL : IsAnalyticallyInvertibleOn σ L) : ContinuousOn L {s : ℂ | σ ≤ s.re} :=
  fun _ hs ↦ (hL.analyticAt hs).continuousAt.continuousWithinAt

theorem IsAnalyticallyInvertibleOn.mono {σ₁ σ₂ : ℝ} {L : ℂ → ℂ} (hσ : σ₁ ≤ σ₂)
    (hL : IsAnalyticallyInvertibleOn σ₁ L) : IsAnalyticallyInvertibleOn σ₂ L :=
  isAnalyticallyInvertibleOn_iff_forall_analyticAt.mpr fun s hs ↦
    isAnalyticallyInvertibleOn_iff_forall_analyticAt.mp hL s (hσ.trans hs)

/-- Congruence on any open neighborhood `V` of `{s | σ ≤ s.re}`. -/
theorem IsAnalyticallyInvertibleOn.congr_of_isOpen {σ : ℝ} {f g : ℂ → ℂ} {V : Set ℂ}
    (hV : IsOpen V) (hsub : {s : ℂ | σ ≤ s.re} ⊆ V) (heq : Set.EqOn f g V)
    (hf : IsAnalyticallyInvertibleOn σ f) : IsAnalyticallyInvertibleOn σ g :=
  isAnalyticallyInvertibleOn_iff_forall_analyticAt.mpr fun _ hs ↦
    ⟨(hf.analyticAt hs).congr (Filter.eventually_of_mem (hV.mem_nhds (hsub hs)) heq),
     (heq (hsub hs)) ▸ hf.ne_zero hs⟩

/-- Shrinking yields an open neighborhood of `{s | σ ≤ s.re}` where `L` is analytic and
everywhere nonvanishing. -/
theorem IsAnalyticallyInvertibleOn.exists_isOpen_nonvanishing {σ : ℝ} {L : ℂ → ℂ}
    (hL : IsAnalyticallyInvertibleOn σ L) :
    ∃ U : Set ℂ, IsOpen U ∧ {s : ℂ | σ ≤ s.re} ⊆ U ∧ AnalyticOnNhd ℂ L U ∧
      ∀ z ∈ U, L z ≠ 0 :=
  let ⟨U, hU, hsub, hana, hne⟩ := hL
  ⟨U ∩ {z : ℂ | L z ≠ 0},
    isOpen_iff_mem_nhds.mpr fun z ⟨hzU, hzne⟩ ↦ Filter.inter_mem (hU.mem_nhds hzU)
      ((hana z hzU).continuousAt.tendsto.eventually_ne hzne),
    fun s hs ↦ ⟨hsub hs, hne s hs⟩, hana.mono Set.inter_subset_left, fun _ hz ↦ hz.2⟩

theorem isAnalyticallyInvertibleOn_const {σ : ℝ} {c : ℂ} (hc : c ≠ 0) :
    IsAnalyticallyInvertibleOn σ (fun _ ↦ c) :=
  ⟨Set.univ, isOpen_univ, Set.subset_univ _, analyticOnNhd_const, fun _ _ ↦ hc⟩

theorem isAnalyticallyInvertible_one : IsAnalyticallyInvertible (fun _ ↦ (1 : ℂ)) :=
  isAnalyticallyInvertibleOn_const one_ne_zero

theorem IsAnalyticallyInvertibleOn.mul {σ : ℝ} {f g : ℂ → ℂ}
    (hf : IsAnalyticallyInvertibleOn σ f) (hg : IsAnalyticallyInvertibleOn σ g) :
    IsAnalyticallyInvertibleOn σ (fun s ↦ f s * g s) :=
  isAnalyticallyInvertibleOn_iff_forall_analyticAt.mpr fun _ hs ↦
    ⟨(hf.analyticAt hs).mul (hg.analyticAt hs), mul_ne_zero (hf.ne_zero hs) (hg.ne_zero hs)⟩

theorem IsAnalyticallyInvertibleOn.inv {σ : ℝ} {f : ℂ → ℂ}
    (hf : IsAnalyticallyInvertibleOn σ f) : IsAnalyticallyInvertibleOn σ (fun s ↦ (f s)⁻¹) :=
  isAnalyticallyInvertibleOn_iff_forall_analyticAt.mpr fun _ hs ↦
    ⟨(hf.analyticAt hs).inv (hf.ne_zero hs), inv_ne_zero (hf.ne_zero hs)⟩

theorem IsAnalyticallyInvertibleOn.div {σ : ℝ} {f g : ℂ → ℂ}
    (hf : IsAnalyticallyInvertibleOn σ f) (hg : IsAnalyticallyInvertibleOn σ g) :
    IsAnalyticallyInvertibleOn σ (fun s ↦ f s / g s) := by
  simpa only [div_eq_mul_inv] using hf.mul hg.inv

theorem IsAnalyticallyInvertibleOn.pow {σ : ℝ} {f : ℂ → ℂ}
    (hf : IsAnalyticallyInvertibleOn σ f) (n : ℕ) :
    IsAnalyticallyInvertibleOn σ (fun s ↦ f s ^ n) :=
  isAnalyticallyInvertibleOn_iff_forall_analyticAt.mpr fun _ hs ↦
    ⟨(hf.analyticAt hs).pow n, pow_ne_zero n (hf.ne_zero hs)⟩

theorem IsAnalyticallyInvertibleOn.zpow {σ : ℝ} {f : ℂ → ℂ}
    (hf : IsAnalyticallyInvertibleOn σ f) (n : ℤ) :
    IsAnalyticallyInvertibleOn σ (fun s ↦ f s ^ n) := by
  cases n with
  | ofNat m => simpa only [Int.ofNat_eq_natCast, zpow_natCast] using hf.pow m
  | negSucc m => simpa only [zpow_negSucc] using (hf.pow (m + 1)).inv

/-- Finite products of analytically invertible functions are analytically invertible. -/
theorem isAnalyticallyInvertibleOn_finsetProd {ι : Type*} {σ : ℝ} (S : Finset ι)
    (F : ι → ℂ → ℂ) (hF : ∀ i ∈ S, IsAnalyticallyInvertibleOn σ (F i)) :
    IsAnalyticallyInvertibleOn σ (fun s ↦ ∏ i ∈ S, F i s) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty] using isAnalyticallyInvertibleOn_const (σ := σ) one_ne_zero
  | @insert a s ha ih =>
    simpa only [Finset.prod_insert ha] using
      (hF a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Brauer virtual-character products of analytically invertible functions are analytically
invertible. -/
theorem isAnalyticallyInvertibleOn_finsetProd_zpow {ι : Type*} {σ : ℝ} (S : Finset ι)
    (F : ι → ℂ → ℂ) (a : ι → ℤ) (hF : ∀ i ∈ S, IsAnalyticallyInvertibleOn σ (F i)) :
    IsAnalyticallyInvertibleOn σ (fun s ↦ ∏ i ∈ S, F i s ^ a i) :=
  isAnalyticallyInvertibleOn_finsetProd S (fun i s ↦ F i s ^ a i)
    fun i hi ↦ (hF i hi).zpow (a i)

/-- Horizontal translation by `w : ℂ` shifts the abscissa from `σ` to `σ - w.re`. -/
theorem IsAnalyticallyInvertibleOn.comp_add_right {σ : ℝ} {L : ℂ → ℂ}
    (hL : IsAnalyticallyInvertibleOn σ L) (w : ℂ) :
    IsAnalyticallyInvertibleOn (σ - w.re) (fun s ↦ L (s + w)) :=
  isAnalyticallyInvertibleOn_iff_forall_analyticAt.mpr fun s hs ↦
    have hsw : σ ≤ (s + w).re := by rw [Complex.add_re]; linarith
    ⟨(hL.analyticAt hsw).comp (f := fun z : ℂ ↦ z + w) (analyticAt_id.add analyticAt_const),
      hL.ne_zero hsw⟩

/-- Horizontal translation equivalence: `s ↦ L (s + w)` is analytically invertible on
`{s | σ - w.re ≤ s.re}` iff `L` is analytically invertible on `{s | σ ≤ s.re}`. -/
theorem isAnalyticallyInvertibleOn_comp_add_right_iff {σ : ℝ} {L : ℂ → ℂ} (w : ℂ) :
    IsAnalyticallyInvertibleOn (σ - w.re) (fun s ↦ L (s + w)) ↔
      IsAnalyticallyInvertibleOn σ L :=
  ⟨fun h ↦ by
      have hback := h.comp_add_right (-w)
      rwa [show σ - w.re - (-w).re = σ by simp,
        show (fun s : ℂ ↦ L (s + -w + w)) = L from funext fun s ↦ by simp] at hback,
    fun h ↦ h.comp_add_right w⟩

/-- **Half-weight normalization equivalence**: `L` is analytically invertible on
`{s : ℂ | 1 + ω / 2 ≤ s.re}` iff `s ↦ L (s + (ω / 2 : ℝ))` is analytically invertible on
`{s : ℂ | 1 ≤ s.re}`. -/
theorem isAnalyticallyInvertible_comp_add_half_iff {ω : ℝ} {L : ℂ → ℂ} :
    IsAnalyticallyInvertibleOn (1 + ω / 2) L ↔
      IsAnalyticallyInvertible (fun s ↦ L (s + ((ω / 2 : ℝ) : ℂ))) := by
  simpa [Complex.ofReal_re] using
    (isAnalyticallyInvertibleOn_comp_add_right_iff (σ := 1 + ω / 2) (L := L)
      ((ω / 2 : ℝ) : ℂ)).symm

/-- Holomorphy of `logDeriv L` on an open neighborhood of `{s | σ ≤ s.re}`. -/
theorem IsAnalyticallyInvertibleOn.exists_isOpen_analyticOnNhd_logDeriv {σ : ℝ} {L : ℂ → ℂ}
    (hL : IsAnalyticallyInvertibleOn σ L) :
    ∃ U : Set ℂ, IsOpen U ∧ {s : ℂ | σ ≤ s.re} ⊆ U ∧ AnalyticOnNhd ℂ (logDeriv L) U := by
  obtain ⟨U, hU, hsub, hana, hne⟩ := hL.exists_isOpen_nonvanishing
  refine ⟨U, hU, hsub, fun z hz ↦ ?_⟩
  rw [show logDeriv L = fun w ↦ deriv L w / L w from funext fun w ↦ logDeriv_apply L w]
  exact (hana z hz).deriv.div (hana z hz) (hne z hz)

/-- Continuity of `logDeriv L` on `{s | σ ≤ s.re}`. -/
theorem IsAnalyticallyInvertibleOn.continuousOn_logDeriv {σ : ℝ} {L : ℂ → ℂ}
    (hL : IsAnalyticallyInvertibleOn σ L) :
    ContinuousOn (logDeriv L) {s : ℂ | σ ≤ s.re} :=
  let ⟨_, _, hsub, hana⟩ := hL.exists_isOpen_analyticOnNhd_logDeriv
  fun _ hs ↦ (hana _ (hsub hs)).continuousAt.continuousWithinAt

/-- Cancellation by an analytically invertible factor: if `f * g = h` and `h`, `g` are analytically
invertible on `{s | σ ≤ s.re}`, then so is `f`. -/
theorem IsAnalyticallyInvertibleOn.left_of_mul_eq {σ : ℝ} {f g h : ℂ → ℂ}
    (hh : IsAnalyticallyInvertibleOn σ h) (hg : IsAnalyticallyInvertibleOn σ g)
    (hfg : ∀ s : ℂ, f s * g s = h s) : IsAnalyticallyInvertibleOn σ f :=
  let ⟨_, hU, hsub, _, hne⟩ := hg.exists_isOpen_nonvanishing
  (hh.div hg).congr_of_isOpen hU hsub fun z hz ↦ div_eq_of_eq_mul (hne z hz) (hfg z).symm

/-- **Meromorphic normal-form cancellation (Asai / Grbac–Shahidi principle)**: if `f` and `g` are
meromorphic in normal form on `U ⊇ {s | σ ≤ s.re}`, `f * g` is analytically invertible on
`{s | σ ≤ s.re}`, and neither `f` nor `g` has a zero on `{s | σ ≤ s.re}` (`meromorphicOrderAt ≤ 0`),
then both `f` and `g` are analytically invertible on `{s | σ ≤ s.re}`. -/
theorem IsAnalyticallyInvertibleOn.and_of_mul_of_meromorphicNFOn {σ : ℝ} {f g : ℂ → ℂ} {U : Set ℂ}
    (hsub : {s : ℂ | σ ≤ s.re} ⊆ U) (hf : MeromorphicNFOn f U) (hg : MeromorphicNFOn g U)
    (hfg : IsAnalyticallyInvertibleOn σ (fun s ↦ f s * g s))
    (hord_f : ∀ s : ℂ, σ ≤ s.re → meromorphicOrderAt f s ≤ 0)
    (hord_g : ∀ s : ℂ, σ ≤ s.re → meromorphicOrderAt g s ≤ 0) :
    IsAnalyticallyInvertibleOn σ f ∧ IsAnalyticallyInvertibleOn σ g := by
  have hzero : ∀ s : ℂ, σ ≤ s.re →
      meromorphicOrderAt f s = 0 ∧ meromorphicOrderAt g s = 0 := fun s hs ↦ by
    have hsum : meromorphicOrderAt f s + meromorphicOrderAt g s = 0 := by
      rw [← meromorphicOrderAt_mul (hf (hsub hs)).meromorphicAt (hg (hsub hs)).meromorphicAt,
        show f * g = fun z ↦ f z * g z from rfl, (hfg.analyticAt hs).meromorphicOrderAt_eq,
        (hfg.analyticAt hs).analyticOrderAt_eq_zero.mpr (hfg.ne_zero hs)]
      rfl
    have hle_f := hord_f s hs; have hle_g := hord_g s hs
    obtain ⟨mf, hmf⟩ := WithTop.ne_top_iff_exists.mp
      (ne_of_lt (lt_of_le_of_lt hle_f (WithTop.coe_lt_top (0 : ℤ))))
    obtain ⟨mg, hmg⟩ := WithTop.ne_top_iff_exists.mp
      (ne_of_lt (lt_of_le_of_lt hle_g (WithTop.coe_lt_top (0 : ℤ))))
    rw [← hmf] at hle_f hsum; rw [← hmg] at hle_g hsum
    have hmf_le : mf ≤ 0 := by exact_mod_cast hle_f
    have hmg_le : mg ≤ 0 := by exact_mod_cast hle_g
    have hadd : mf + mg = 0 := WithTop.coe_injective (by simpa [WithTop.coe_add] using hsum)
    exact ⟨by rw [← hmf, show mf = 0 by omega]; rfl, by rw [← hmg, show mg = 0 by omega]; rfl⟩
  have hinv : ∀ {φ : ℂ → ℂ}, MeromorphicNFOn φ U →
      (∀ s, σ ≤ s.re → meromorphicOrderAt φ s = 0) → IsAnalyticallyInvertibleOn σ φ :=
    fun hφ h0 ↦ isAnalyticallyInvertibleOn_iff_forall_analyticAt.mpr fun s hs ↦
      ⟨(hφ (hsub hs)).meromorphicOrderAt_nonneg_iff_analyticAt.mp (le_of_eq (h0 s hs).symm),
       (hφ (hsub hs)).meromorphicOrderAt_eq_zero_iff.mp (h0 s hs)⟩
  exact ⟨hinv hf fun s hs ↦ (hzero s hs).1, hinv hg fun s hs ↦ (hzero s hs).2⟩

/-- Left factor extraction from `IsAnalyticallyInvertibleOn.and_of_mul_of_meromorphicNFOn`. -/
theorem IsAnalyticallyInvertibleOn.left_of_mul_of_meromorphicNFOn {σ : ℝ} {f g : ℂ → ℂ} {U : Set ℂ}
    (hsub : {s : ℂ | σ ≤ s.re} ⊆ U) (hf : MeromorphicNFOn f U) (hg : MeromorphicNFOn g U)
    (hfg : IsAnalyticallyInvertibleOn σ (fun s ↦ f s * g s))
    (hord_f : ∀ s : ℂ, σ ≤ s.re → meromorphicOrderAt f s ≤ 0)
    (hord_g : ∀ s : ℂ, σ ≤ s.re → meromorphicOrderAt g s ≤ 0) :
    IsAnalyticallyInvertibleOn σ f :=
  (hfg.and_of_mul_of_meromorphicNFOn hsub hf hg hord_f hord_g).1

/-! #### Bridges to standard Lean axioms Hecke and Abelian Artin `L`-Functions -/

private theorem isAnalyticallyInvertible_continuedLFunctionOfWeight_of_differentiableOn
    {K : Type} [Field K] [NumberField K] {w : TauCeti.UnitaryIdealWeight K}
    (hdiff : DifferentiableOn ℂ (TauCeti.continuedLFunctionOfWeight w)
      {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re})
    (hne : ∀ s : ℂ, 1 ≤ s.re → TauCeti.continuedLFunctionOfWeight w s ≠ 0) :
    IsAnalyticallyInvertible (TauCeti.continuedLFunctionOfWeight w) :=
  have hopen : IsOpen {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  ⟨_, hopen, fun _ hs ↦ (TauCeti.cancellationExponent_lt_one (K := K)).trans_le hs,
    hdiff.analyticOnNhd hopen, hne⟩

section ClassFieldBridges
open TauCeti.ClassFieldTheory

/-- For finite abelian `L / K` and nontrivial `χ : Gal(L / K) →* ℂˣ`, the continued abelian Artin
`L`-function `continuedLFunctionOfWeight χ.galoisCharacterUnitaryWeight` is analytically invertible
on `{s : ℂ | 1 ≤ s.re}`. -/
theorem isAnalyticallyInvertible_continuedLFunctionOfWeight_galoisCharacterUnitaryWeight
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] {χ : Gal(L/K) →* ℂˣ} (hχ : χ ≠ 1) :
    IsAnalyticallyInvertible (TauCeti.continuedLFunctionOfWeight χ.galoisCharacterUnitaryWeight) :=
  isAnalyticallyInvertible_continuedLFunctionOfWeight_of_differentiableOn
    (differentiableOn_continuedLFunctionOfWeight_galoisCharacterUnitaryWeight hχ)
    (fun _ hs ↦ continuedLFunctionOfWeight_galoisCharacterUnitaryWeight_ne_zero hχ hs)

/-- For finite abelian `L / K` and nontrivial `χ : Gal(L / K) →* ℂˣ`, the primitive Artin–Hecke
`L`-function of `χ` is analytically invertible on `{s : ℂ | 1 ≤ s.re}`. -/
theorem isAnalyticallyInvertible_continuedLFunctionOfWeight_primitiveArtinCharacter
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsAbelianGalois K L] {χ : Gal(L/K) →* ℂˣ} (hχ : χ ≠ 1) :
    IsAnalyticallyInvertible (TauCeti.continuedLFunctionOfWeight
      (primitiveArtinCharacter K L χ).character.toUnitaryIdealWeight) :=
  isAnalyticallyInvertible_continuedLFunctionOfWeight_of_differentiableOn
    (differentiableOn_continuedLFunctionOfWeight_primitiveArtinCharacter hχ)
    (fun _ hs ↦ continuedLFunctionOfWeight_primitiveArtinCharacter_ne_zero hχ hs)

/-- For any modulus `𝔪` and nontrivial `ψ : RayClassCharacter 𝔪`,
`continuedLFunctionOfWeight ψ.toUnitaryIdealWeight` is analytically invertible on `Re s ≥ 1`. -/
theorem isAnalyticallyInvertible_continuedLFunctionOfWeight_rayClassCharacter
    {K : Type} [Field K] [NumberField K] {𝔪 : TauCeti.GlobalNumberFields.Modulus K}
    {ψ : TauCeti.GlobalNumberFields.RayClassCharacter 𝔪} (hψ : ψ ≠ 1) :
    IsAnalyticallyInvertible (TauCeti.continuedLFunctionOfWeight ψ.toUnitaryIdealWeight) :=
  isAnalyticallyInvertible_continuedLFunctionOfWeight_of_differentiableOn
    (TauCeti.differentiableOn_continuedLFunctionOfWeight
      (TauCeti.GlobalNumberFields.RayClassCharacter.hasCancellation_toUnitaryIdealWeight hψ))
    (fun _ hs ↦ continuedLFunctionOfWeight_rayClassCharacter_ne_zero hψ hs)

end ClassFieldBridges

/-! #### Non-Vacuity and Non-Tautology Witnesses -/

/-- Positive witness: `s ↦ s` is analytically invertible on `{s | 1 ≤ s.re}`. -/
theorem isAnalyticallyInvertible_id : IsAnalyticallyInvertible (fun s : ℂ ↦ s) :=
  ⟨Set.univ, isOpen_univ, Set.subset_univ _, analyticOnNhd_id, fun _ hs h0 ↦ by
    have : (1 : ℝ) ≤ (0 : ℂ).re := h0 ▸ hs; norm_num at this⟩

/-- Negative witness: `s ↦ s - 1` vanishes at `s = 1`. -/
theorem not_isAnalyticallyInvertible_sub_one : ¬ IsAnalyticallyInvertible (fun s : ℂ ↦ s - 1) :=
  fun h ↦ h.ne_zero (s := 1) (by simp) (sub_self 1)

/-- Negative witness: `s ↦ (s - 1)⁻¹` has a pole at `s = 1`. -/
theorem not_isAnalyticallyInvertible_inv_sub_one :
    ¬ IsAnalyticallyInvertible (fun s : ℂ ↦ (s - 1)⁻¹) :=
  fun h ↦ h.ne_zero (s := 1) (by simp) (by simp)

end AnalyticInvertibility

/-! ### Part 2: Monomial Brauer Induction with Nilpotent Subgroups -/

section MonomialBrauer

private noncomputable def nilpotentIndLin {G : Type} [Group G] [Finite G]
    (p : Σ H : {H : Subgroup G // Group.IsNilpotent H}, H.1 →* ℂˣ) : G → ℂ :=
  Subgroup.indClassFun p.1.1 fun h ↦ (p.2 h : ℂ)

private theorem nilpotentIndLin_mem_virtualCharacters {G : Type} [Group G] [Finite G]
    (p : Σ H : {H : Subgroup G // Group.IsNilpotent H}, H.1 →* ℂˣ) :
    nilpotentIndLin p ∈ TauCeti.virtualCharacters ℂ G := by
  have hchar : (TauCeti.indFDRep (FDRep.ofLinearCharacter p.2)).character = nilpotentIndLin p := by
    rw [← Subgroup.indClassFun_ofFDRep_character]
    exact congrArg (Subgroup.indClassFun p.1.1) (funext fun h ↦ FDRep.char_ofLinearCharacter p.2 h)
  rw [← hchar]; exact TauCeti.character_mem_virtualCharacters _

private theorem virtualCharacters_eq_closure_nilpotentIndLin (G : Type) [Group G] [Finite G] :
    TauCeti.virtualCharacters ℂ G =
      AddSubgroup.closure (Set.range (nilpotentIndLin (G := G))) := by
  refine le_antisymm ?_
    ((AddSubgroup.closure_le _).mpr fun _ ⟨p, hp⟩ ↦ hp ▸ nilpotentIndLin_mem_virtualCharacters p)
  rw [← TauCeti.ClassFunction.indVirtualCharacters_eq_virtualCharacters_isElementary
      (k := ℂ) (G := G),
    TauCeti.ClassFunction.indVirtualCharacters_eq_indCharacterSpanInt
      (fun E _ ↦ Ne.isUnit (Nat.cast_ne_zero.mpr Nat.card_pos.ne'))]
  refine TauCeti.ClassFunction.indCharacterSpanInt_le_iff.mpr fun E hE n ρ hρ ↦ ?_
  have : Group.IsNilpotent E := hE.isNilpotent
  let W : FDRep ℂ E := FDRep.of ρ
  have : Representation.IsIrreducible W.ρ := hρ
  have : CategoryTheory.Simple W := FDRep.simple_of_isIrreducible W
  obtain ⟨L₀, χ₀, hχ₀⟩ := FDRep.exists_character_eq_indClassFun_of_isNilpotent W
  obtain ⟨L, hLE, rfl⟩ : ∃ L ≤ E, L.subgroupOf E = L₀ :=
    ⟨L₀.map E.subtype, Subgroup.map_subtype_le L₀,
      Subgroup.comap_map_eq_self_of_injective E.subtype_injective L₀⟩
  have hL_nilp : Group.IsNilpotent L :=
    (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe hLE)).mp (Subgroup.isNilpotent _)
  let χ : L →* ℂˣ := χ₀.comp (Subgroup.subgroupOfEquivOfLe hLE).symm.toMonoidHom
  have hEq :
      ((E.indClassFunction (TauCeti.ClassFunction.ofCharacter ρ) :
          TauCeti.ClassFunction ℂ G) : G → ℂ) = nilpotentIndLin ⟨⟨L, hL_nilp⟩, χ⟩ := by
    have hstep1 :
        ((E.indClassFunction (TauCeti.ClassFunction.ofCharacter ρ) :
            TauCeti.ClassFunction ℂ G) : G → ℂ) = Subgroup.indClassFun E W.character :=
      funext fun g ↦ by
        rw [Subgroup.indClassFunction_apply]
        exact congrFun (congrArg (Subgroup.indClassFun E)
          (funext fun e ↦ by rw [TauCeti.ClassFunction.ofCharacter_apply]; rfl)) g
    rw [hstep1, hχ₀]
    refine (congrArg (Subgroup.indClassFun E)
      (congrArg (Subgroup.indClassFun (L.subgroupOf E)) (funext fun x ↦ by simp [χ]))).trans
      (Subgroup.indClassFun_indClassFun_subgroupOf (k := ℂ) L hLE (f := fun x : L ↦ (χ x : ℂ))
        fun y s ↦ by simp [map_mul, map_inv, mul_comm])
  rw [hEq]; exact AddSubgroup.subset_closure ⟨⟨⟨L, hL_nilp⟩, χ⟩, rfl⟩

/-- **Monomial Brauer induction with nilpotent (hence solvable) subgroups**: every virtual character
`f ∈ virtualCharacters ℂ G` is a finite `ℤ`-linear combination of characters induced from
one-dimensional characters of nilpotent—and hence solvable—subgroups `H i ≤ G`. -/
theorem exists_monomial_brauer_decomposition {G : Type} [Group G] [Finite G]
    {f : G → ℂ} (hf : f ∈ TauCeti.virtualCharacters ℂ G) :
    ∃ (n : ℕ) (H : Fin n → Subgroup G) (ψ : ∀ i : Fin n, H i →* ℂˣ) (a : Fin n → ℤ),
      (∀ i : Fin n, Group.IsNilpotent (H i)) ∧ (∀ i : Fin n, Group.IsSolvable (H i)) ∧
      ∀ g : G,
        f g = ∑ i : Fin n, (a i : ℂ) * Subgroup.indClassFun (H i) (fun h ↦ (ψ i h : ℂ)) g := by
  have hbundled : ∃ (n : ℕ) (p : Fin n → Σ H : {H : Subgroup G // Group.IsNilpotent H}, H.1 →* ℂˣ)
      (a : Fin n → ℤ), ∀ g : G, f g = ∑ i : Fin n, (a i : ℂ) * nilpotentIndLin (p i) g := by
    rw [virtualCharacters_eq_closure_nilpotentIndLin G] at hf
    induction hf using AddSubgroup.closure_induction with
    | mem x hx => obtain ⟨p₀, rfl⟩ := hx; exact ⟨1, fun _ ↦ p₀, fun _ ↦ 1, fun _ ↦ by simp⟩
    | zero => exact ⟨0, Fin.elim0, Fin.elim0, fun _ ↦ by simp⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨n₁, p₁, a₁, hx⟩ := ihx; obtain ⟨n₂, p₂, a₂, hy⟩ := ihy
      refine ⟨n₁ + n₂, Fin.addCases p₁ p₂, Fin.addCases a₁ a₂, fun g ↦ ?_⟩
      rw [Pi.add_apply, hx g, hy g, Fin.sum_univ_add]; simp
    | neg x _ ih =>
      obtain ⟨n, p, a, hx⟩ := ih
      refine ⟨n, p, fun i ↦ -a i, fun g ↦ ?_⟩
      rw [Pi.neg_apply, hx g, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
  obtain ⟨n, p, a, hsum⟩ := hbundled
  exact ⟨n, fun i ↦ (p i).1.1, fun i ↦ (p i).2, a, fun i ↦ (p i).1.2,
    fun i ↦ have := (p i).1.2; inferInstance, hsum⟩

/-- **Monomial Brauer induction for finite-dimensional complex representations**. -/
theorem exists_monomial_brauer_decomposition_representation {G : Type} [Group G] [Finite G]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (ρ : Representation ℂ G V) :
    ∃ (n : ℕ) (H : Fin n → Subgroup G) (ψ : ∀ i : Fin n, H i →* ℂˣ) (a : Fin n → ℤ),
      (∀ i : Fin n, Group.IsNilpotent (H i)) ∧ (∀ i : Fin n, Group.IsSolvable (H i)) ∧
      ∀ g : G, ρ.character g =
        ∑ i : Fin n, (a i : ℂ) * Subgroup.indClassFun (H i) (fun h ↦ (ψ i h : ℂ)) g := by
  let e : V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) := (Module.finBasis ℂ V).equivFun
  let ρ' : Representation ℂ G (Fin (Module.finrank ℂ V) → ℂ) :=
    { toFun := fun g ↦ e.conj (ρ g)
      map_one' := by ext x; simp [LinearEquiv.conj_apply]
      map_mul' := fun g h ↦ by ext x; simp [LinearEquiv.conj_apply, map_mul] }
  rw [show ρ.character = (FDRep.of ρ').character from
    funext fun g ↦ (LinearMap.trace_conj' (ρ g) e).symm]
  exact exists_monomial_brauer_decomposition (TauCeti.character_mem_virtualCharacters (FDRep.of ρ'))

end MonomialBrauer

/-! ### Part 3: Local Euler Factors and Weyl Half-Weight Shift Identities -/

section EulerFactor

section MatrixEulerFactor

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Local Euler polynomial factor `det(1 - q⁻ˢ M)` attached to `M`, via `Matrix.charpolyRev`. -/
noncomputable def eulerFactor (M : Matrix ι ι ℂ) (q : ℝ) (s : ℂ) : ℂ :=
  (Matrix.charpolyRev M).eval ((q : ℂ) ^ (-s))

/-- Definitional expansion of `eulerFactor`. -/
theorem eulerFactor_def (M : Matrix ι ι ℂ) (q : ℝ) (s : ℂ) :
    eulerFactor M q s = (Matrix.charpolyRev M).eval ((q : ℂ) ^ (-s)) := by rw [eulerFactor]

@[simp, grind =]
theorem eulerFactor_zero (q : ℝ) (s : ℂ) : eulerFactor (0 : Matrix ι ι ℂ) q s = 1 := by
  rw [eulerFactor_def, Matrix.charpolyRev_zero, Polynomial.eval_one]

/-- The local Euler factor of a diagonal matrix is `∏ i, (1 - d i * q⁻ˢ)`. -/
theorem eulerFactor_diagonal (d : ι → ℂ) (q : ℝ) (s : ℂ) :
    eulerFactor (Matrix.diagonal d) q s = ∏ i : ι, (1 - d i * (q : ℂ) ^ (-s)) := by
  rw [eulerFactor_def, Matrix.charpolyRev_diagonal, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp

/-- Cyclicity of local Euler factors: `eulerFactor (A * B) q s = eulerFactor (B * A) q s`. -/
theorem eulerFactor_mul_comm (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) (q : ℝ) (s : ℂ) :
    eulerFactor (A * B) q s = eulerFactor (B * A) q s := by
  rw [eulerFactor_def, Matrix.charpolyRev_mul_comm, ← eulerFactor_def]

/-- Conjugation invariance of local Euler factors under invertible matrices (`U.det ≠ 0`). -/
theorem eulerFactor_conj {U : Matrix ι ι ℂ} (hU : U.det ≠ 0) (M : Matrix ι ι ℂ) (q : ℝ) (s : ℂ) :
    eulerFactor (U * M * U⁻¹) q s = eulerFactor M q s := by
  rw [Matrix.mul_assoc, eulerFactor_mul_comm, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul U (isUnit_iff_ne_zero.mpr hU), Matrix.mul_one]

/-- Multiplicativity of local Euler factors on block upper-triangular matrices. -/
@[simp, grind =]
theorem eulerFactor_fromBlocks_zero₂₁ (A : Matrix ι ι ℂ) (B : Matrix ι κ ℂ) (D : Matrix κ κ ℂ)
    (q : ℝ) (s : ℂ) :
    eulerFactor (Matrix.fromBlocks A B 0 D) q s = eulerFactor A q s * eulerFactor D q s := by
  rw [eulerFactor_def, Matrix.charpolyRev_fromBlocks_zero₂₁, Polynomial.eval_mul,
    ← eulerFactor_def, ← eulerFactor_def]

private theorem eval_charpolyRev_smul {R : Type*} [CommRing R] (c : R) (M : Matrix ι ι R) (x : R) :
    (c • M).charpolyRev.eval x = M.charpolyRev.eval (c * x) := by
  rw [Matrix.charpolyRev, Matrix.charpolyRev, ← Polynomial.coe_evalRingHom,
    ← Polynomial.coe_evalRingHom, RingHom.map_det, RingHom.map_det]
  congr 1; ext i j; by_cases h : i = j <;> simp [h] <;> ring

/-- Scalar scaling inside `eulerFactor` rescales the evaluation point by `c`. -/
theorem eulerFactor_smul (c : ℂ) (M : Matrix ι ι ℂ) (q : ℝ) (s : ℂ) :
    eulerFactor (c • M) q s = (Matrix.charpolyRev M).eval (c * (q : ℂ) ^ (-s)) := by
  rw [eulerFactor_def, eval_charpolyRev_smul]

/-- **Weyl weight-`ω` shift identity** for matrix local Euler factors: for `0 < q` and `ω : ℝ`,
scaling `M` by `q ^ (-(ω / 2))` shifts `s` to `s + ω / 2`. -/
theorem eulerFactor_smul_rpow_neg_half (M : Matrix ι ι ℂ) {q : ℝ} (hq : 0 < q) (ω : ℝ) (s : ℂ) :
    eulerFactor (((q ^ (-(ω / 2)) : ℝ) : ℂ) • M) q s =
      eulerFactor M q (s + ((ω / 2 : ℝ) : ℂ)) := by
  rw [eulerFactor_smul, eulerFactor_def]; congr 1
  rw [Complex.ofReal_cpow hq.le, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hq.ne')]
  congr 1; push_cast; ring

/-- Natural-weight specialization (`ω = n`, the `Sym^n` shift `s ↦ s + n / 2`). -/
theorem eulerFactor_smul_rpow_neg_half_nat (M : Matrix ι ι ℂ) {q : ℝ} (hq : 0 < q) (n : ℕ)
    (s : ℂ) :
    eulerFactor (((q ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) • M) q s =
      eulerFactor M q (s + (n : ℂ) / 2) := by
  simpa using eulerFactor_smul_rpow_neg_half M hq (n : ℝ) s

/-- Rankin–Selberg weight specialization (`ω = m + n`, the `Sym^m ⊗ Sym^n` shift). -/
theorem eulerFactor_smul_rpow_neg_half_add (M : Matrix ι ι ℂ) {q : ℝ} (hq : 0 < q) (m n : ℕ)
    (s : ℂ) :
    eulerFactor (((q ^ (-(((m : ℝ) + (n : ℝ)) / 2)) : ℝ) : ℂ) • M) q s =
      eulerFactor M q (s + ((m : ℂ) + (n : ℂ)) / 2) := by
  simpa using eulerFactor_smul_rpow_neg_half M hq ((m : ℝ) + (n : ℝ)) s

end MatrixEulerFactor

section LinearEulerFactor

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]

/-- Local Euler polynomial factor `det(1 - q⁻ˢ f)` for an endomorphism `f`, via
`LinearMap.projectiveCharpolyRev`. -/
noncomputable def linearEulerFactor (f : V →ₗ[ℂ] V) (q : ℝ) (s : ℂ) : ℂ :=
  f.projectiveCharpolyRev.eval ((q : ℂ) ^ (-s))

/-- Definitional expansion of `linearEulerFactor`. -/
theorem linearEulerFactor_def (f : V →ₗ[ℂ] V) (q : ℝ) (s : ℂ) :
    linearEulerFactor f q s = f.projectiveCharpolyRev.eval ((q : ℂ) ^ (-s)) := by
  rw [linearEulerFactor]

/-- In any finite basis `b`, `linearEulerFactor f q s` equals `eulerFactor` of its matrix. -/
theorem linearEulerFactor_eq_eulerFactor_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℂ V) (f : V →ₗ[ℂ] V) (q : ℝ) (s : ℂ) :
    linearEulerFactor f q s = eulerFactor (LinearMap.toMatrix b b f) q s := by
  rw [linearEulerFactor_def, LinearMap.projectiveCharpolyRev_eq_charpolyRev b f, eulerFactor_def]

/-- Transport invariance of `linearEulerFactor` along any intertwining linear isomorphism. -/
theorem linearEulerFactor_conj (e : V ≃ₗ[ℂ] W) {f : V →ₗ[ℂ] V} {g : W →ₗ[ℂ] W}
    (hfg : ∀ x : V, g (e x) = e (f x)) (q : ℝ) (s : ℂ) :
    linearEulerFactor g q s = linearEulerFactor f q s := by
  rw [linearEulerFactor_def, linearEulerFactor_def,
    LinearMap.projectiveCharpolyRev_eq_map_of_comp_eq e hfg, Polynomial.map_id]

/-- **Weyl weight-`ω` shift identity** for linear-map local Euler factors. -/
theorem linearEulerFactor_smul_rpow_neg_half (f : V →ₗ[ℂ] V) {q : ℝ} (hq : 0 < q) (ω : ℝ) (s : ℂ) :
    linearEulerFactor (((q ^ (-(ω / 2)) : ℝ) : ℂ) • f) q s =
      linearEulerFactor f q (s + ((ω / 2 : ℝ) : ℂ)) := by
  let b := Module.finBasis ℂ V
  rw [linearEulerFactor_eq_eulerFactor_toMatrix b, linearEulerFactor_eq_eulerFactor_toMatrix b,
    map_smul, eulerFactor_smul_rpow_neg_half _ hq ω s]

end LinearEulerFactor
end EulerFactor
end PaperLib.SatoTate

/-! ### Part 4: Product-of-Simple $\mathrm{GL}_2$-Type Abelian Varieties -/

section ProductGL2TypeSection
open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace PaperLib.AlgebraicGeometry.AbelianVariety
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.AbelianVariety

universe u
noncomputable section
variable {K : Type u} [Field K]

/-- Base change of an isogeny preserves `AreIsogenous`. -/
theorem AreIsogenous.baseChange {A B : AbelianVariety K} (hAB : AreIsogenous A B)
    (L : Type u) [Field L] [Algebra K L] : AreIsogenous (A.baseChange L) (B.baseChange L) :=
  let ⟨f, hf⟩ := (areIsogenous_iff A B).mp hAB
  (areIsogenous_iff _ _).mpr ⟨Hom.baseChange f L, hf.baseChange L⟩

private lemma exists_pullbackId_iso_one (A : AbelianVariety K)
    (f : Spec (.of K) ⟶ Spec (.of K)) (hf : f = 𝟙 (Spec (.of K))) :
    ∃ e : (Over.pullback f).obj A.toOver ≅ A.toOver,
      Functor.LaxMonoidal.ε (Over.pullback f) ≫ (Over.pullback f).map η[A.toOver] ≫ e.hom =
        η[A.toOver] := by
  subst hf; refine ⟨Over.pullbackId.app A.toOver, ?_⟩
  change Functor.LaxMonoidal.ε (Over.pullback (𝟙 (Spec (.of K)))) ≫
    (Over.pullback (𝟙 (Spec (.of K)))).map η[A.toOver] ≫ Over.pullbackId.hom.app A.toOver = _
  rw [Over.pullbackId.hom.naturality η[A.toOver], ← Category.assoc,
    show Functor.LaxMonoidal.ε (Over.pullback (𝟙 (Spec (.of K)))) ≫
      Over.pullbackId.hom.app (𝟙_ (Over (Spec (.of K)))) = 𝟙 _ from
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _, Category.id_comp]; rfl

private def baseChangeSelfIso (A : AbelianVariety K) : A.baseChange K ≅ A := by
  have hex := exists_pullbackId_iso_one A (Spec.map (CommRingCat.ofHom (algebraMap K K)))
    (Scheme.Spec.map_id (Opposite.op (CommRingCat.of K)))
  let eOver : (A.baseChange K).toOver ≅ A.toOver := eqToIso (baseChange_toOver A K) ≪≫ hex.choose
  have hOne : η[(A.baseChange K).toOver] ≫ eOver.hom = η[A.toOver] := by
    dsimp only [eOver, Iso.trans_hom, eqToIso.hom]
    rw [← Category.assoc, baseChange_one, Category.assoc]; exact hex.choose_spec
  have hOneInv : η[A.toOver] ≫ eOver.inv = η[(A.baseChange K).toOver] := by
    rw [← hOne, Category.assoc, eOver.hom_inv_id, Category.comp_id]
  refine ⟨(Hom.equivPointed _ _).symm ⟨eOver.hom, hOne⟩,
    (Hom.equivPointed _ _).symm ⟨eOver.inv, hOneInv⟩, ?_, ?_⟩ <;>
  · apply Hom.toOverHom_injective
    simp only [Hom.toOverHom_comp, Hom.toOverHom_id, Hom.toOverHom_equivPointed_symm_apply]
    first | exact eOver.hom_inv_id | exact eOver.inv_hom_id

private def prodMap {A₁ B₁ A₂ B₂ : AbelianVariety K} (f : A₁ ⟶ B₁) (g : A₂ ⟶ B₂) :
    A₁.prod A₂ ⟶ B₁.prod B₂ :=
  AbelianVariety.prod.lift (AbelianVariety.prod.fst A₁ A₂ ≫ f)
    (AbelianVariety.prod.snd A₁ A₂ ≫ g)

private lemma prodMap_comp {A₁ B₁ C₁ A₂ B₂ C₂ : AbelianVariety K}
    (f₁ : A₁ ⟶ B₁) (g₁ : A₂ ⟶ B₂) (f₂ : B₁ ⟶ C₁) (g₂ : B₂ ⟶ C₂) :
    prodMap f₁ g₁ ≫ prodMap f₂ g₂ = prodMap (f₁ ≫ f₂) (g₁ ≫ g₂) := by
  apply AbelianVariety.prod.hom_ext <;> simp [prodMap, ← Category.assoc]

private lemma isPullback_prod_fst_snd (A B : AbelianVariety K) :
    IsPullback (Hom.toSchemeHom (AbelianVariety.prod.fst A B))
      (Hom.toSchemeHom (AbelianVariety.prod.snd A B))
      A.toOver.hom B.toOver.hom :=
  IsPullback.of_iso (IsPullback.of_hasPullback A.toOver.hom B.toOver.hom)
    (eqToIso (prod_toScheme A B)).symm (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp [Hom.toSchemeHom, ← Category.assoc]) (by simp [Hom.toSchemeHom, ← Category.assoc])
    (by simp) (by simp)

private lemma isIsogeny_prodMap {A₁ B₁ A₂ B₂ : AbelianVariety K}
    {f : A₁ ⟶ B₁} {g : A₂ ⟶ B₂} (hf : IsIsogeny f) (hg : IsIsogeny g) :
    IsIsogeny (prodMap f g) := by
  have hpbL : IsPullback (Hom.toSchemeHom (prodMap f (𝟙 A₂)))
      (Hom.toSchemeHom (AbelianVariety.prod.fst A₁ A₂))
      (Hom.toSchemeHom (AbelianVariety.prod.fst B₁ A₂)) (Hom.toSchemeHom f) :=
    IsPullback.of_right
      (by rw [← Hom.toSchemeHom_comp, prodMap, AbelianVariety.prod.lift_snd, Category.comp_id,
            Hom.toSchemeHom_comp_hom]; exact (isPullback_prod_fst_snd A₁ A₂).flip)
      (by rw [← Hom.toSchemeHom_comp, prodMap, AbelianVariety.prod.lift_fst,
            Hom.toSchemeHom_comp])
      (isPullback_prod_fst_snd B₁ A₂).flip
  have hpbR : IsPullback (Hom.toSchemeHom (prodMap (𝟙 B₁) g))
      (Hom.toSchemeHom (AbelianVariety.prod.snd B₁ A₂))
      (Hom.toSchemeHom (AbelianVariety.prod.snd B₁ B₂)) (Hom.toSchemeHom g) :=
    IsPullback.of_right
      (by rw [← Hom.toSchemeHom_comp, prodMap, AbelianVariety.prod.lift_fst, Category.comp_id,
            Hom.toSchemeHom_comp_hom]; exact isPullback_prod_fst_snd B₁ A₂)
      (by rw [← Hom.toSchemeHom_comp, prodMap, AbelianVariety.prod.lift_snd,
            Hom.toSchemeHom_comp])
      (isPullback_prod_fst_snd B₁ B₂)
  rw [show prodMap f g = prodMap f (𝟙 A₂) ≫ prodMap (𝟙 B₁) g by simp [prodMap_comp]]
  exact ((isIsogeny_iff _).mpr ⟨MorphismProperty.of_isPullback hpbL.flip hf.isFinite,
      MorphismProperty.of_isPullback hpbL.flip hf.surjective⟩).comp
    ((isIsogeny_iff _).mpr ⟨MorphismProperty.of_isPullback hpbR.flip hg.isFinite,
      MorphismProperty.of_isPullback hpbR.flip hg.surjective⟩)

private def trivialProdIso (A : AbelianVariety K) : (trivial K).prod A ≅ A :=
  ⟨AbelianVariety.prod.snd _ _, AbelianVariety.prod.inr _ _,
    AbelianVariety.prod.hom_ext (Subsingleton.elim _ _) (by simp [Category.assoc]),
    AbelianVariety.prod.inr_snd _ _⟩

private def prodTrivialIso (A : AbelianVariety K) : A.prod (trivial K) ≅ A :=
  ⟨AbelianVariety.prod.fst _ _, AbelianVariety.prod.inl _ _,
    AbelianVariety.prod.hom_ext (by simp [Category.assoc]) (Subsingleton.elim _ _),
    AbelianVariety.prod.inl_fst _ _⟩

private def prodAssocIsoAux (A B C : AbelianVariety K) :
    (A.prod B).prod C ≅ A.prod (B.prod C) :=
  ⟨AbelianVariety.prod.lift
      (AbelianVariety.prod.fst (A.prod B) C ≫ AbelianVariety.prod.fst A B)
      (AbelianVariety.prod.lift
        (AbelianVariety.prod.fst (A.prod B) C ≫ AbelianVariety.prod.snd A B)
        (AbelianVariety.prod.snd (A.prod B) C)),
    AbelianVariety.prod.lift
      (AbelianVariety.prod.lift (AbelianVariety.prod.fst A (B.prod C))
        (AbelianVariety.prod.snd A (B.prod C) ≫ AbelianVariety.prod.fst B C))
      (AbelianVariety.prod.snd A (B.prod C) ≫ AbelianVariety.prod.snd B C),
    by apply AbelianVariety.prod.hom_ext
       · apply AbelianVariety.prod.hom_ext <;> simp [← Category.assoc]
       · simp [← Category.assoc],
    by apply AbelianVariety.prod.hom_ext
       · simp [← Category.assoc]
       · apply AbelianVariety.prod.hom_ext <;> simp [← Category.assoc]⟩

private def prodCongrIsoAux {A₁ A₂ B₁ B₂ : AbelianVariety K} (e₁ : A₁ ≅ B₁) (e₂ : A₂ ≅ B₂) :
    A₁.prod A₂ ≅ B₁.prod B₂ :=
  ⟨prodMap e₁.hom e₂.hom, prodMap e₁.inv e₂.inv,
    by rw [prodMap_comp, e₁.hom_inv_id, e₂.hom_inv_id]
       apply AbelianVariety.prod.hom_ext <;> simp [prodMap],
    by rw [prodMap_comp, e₁.inv_hom_id, e₂.inv_hom_id]
       apply AbelianVariety.prod.hom_ext <;> simp [prodMap]⟩

private def foldrProdAppendIso : ∀ (L₁ L₂ : List (AbelianVariety K)),
    (L₁ ++ L₂).foldr AbelianVariety.prod (trivial K) ≅
      (L₁.foldr AbelianVariety.prod (trivial K)).prod (L₂.foldr AbelianVariety.prod (trivial K))
  | [], _ => (trivialProdIso _).symm
  | A :: L₁, L₂ =>
    (prodCongrIsoAux (Iso.refl A) (foldrProdAppendIso L₁ L₂)).trans (prodAssocIsoAux A _ _).symm

/-- An abelian variety `A` over `K` is a **product of simple $\mathrm{GL}_2$-type abelian
varieties** if it is isogenous over `K` to the right-associated product
`L.foldr AbelianVariety.prod (trivial K)` of a nonempty finite list `L` of simple
$\mathrm{GL}_2$-type abelian varieties over `K`. -/
def IsProductGL2Type (A : AbelianVariety K) : Prop :=
  ∃ L : List (AbelianVariety K), L ≠ [] ∧ (∀ B ∈ L, IsSimple B ∧ IsGL2Type B) ∧
    AreIsogenous (L.foldr AbelianVariety.prod (trivial K)) A

/-- Definitional equality for `IsProductGL2Type`. -/
theorem isProductGL2Type_def (A : AbelianVariety K) :
    IsProductGL2Type A =
      (∃ L : List (AbelianVariety K), L ≠ [] ∧ (∀ B ∈ L, IsSimple B ∧ IsGL2Type B) ∧
        AreIsogenous (L.foldr AbelianVariety.prod (trivial K)) A) := by rw [IsProductGL2Type]

@[grind =]
theorem isProductGL2Type_iff (A : AbelianVariety K) :
    IsProductGL2Type A ↔
      ∃ L : List (AbelianVariety K), L ≠ [] ∧ (∀ B ∈ L, IsSimple B ∧ IsGL2Type B) ∧
        AreIsogenous (L.foldr AbelianVariety.prod (trivial K)) A := Iff.rfl

/-- `A` is **potentially a product of simple $\mathrm{GL}_2$-type abelian varieties** if
`A.baseChange L` satisfies `IsProductGL2Type` for some finite field extension `L / K`. -/
def IsPotentiallyProductGL2Type (A : AbelianVariety K) : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Module.Finite K L),
    IsProductGL2Type (A.baseChange L)

/-- Definitional equality for `IsPotentiallyProductGL2Type`. -/
theorem isPotentiallyProductGL2Type_def (A : AbelianVariety K) :
    IsPotentiallyProductGL2Type A =
      (∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Module.Finite K L),
        IsProductGL2Type (A.baseChange L)) := by rw [IsPotentiallyProductGL2Type]

@[grind =]
theorem isPotentiallyProductGL2Type_iff (A : AbelianVariety K) :
    IsPotentiallyProductGL2Type A ↔
      ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Module.Finite K L),
        IsProductGL2Type (A.baseChange L) := Iff.rfl

/-- Every abelian variety satisfying `IsProductGL2Type` has nonzero dimension. -/
theorem IsProductGL2Type.dim_ne_zero {A : AbelianVariety K} (hA : IsProductGL2Type A) :
    A.dim ≠ 0 := by
  obtain ⟨L, hne, hL, hisog⟩ := hA
  rcases L with _ | ⟨B, L'⟩
  · exact absurd rfl hne
  · intro h0
    have hprod0 : (B.prod (L'.foldr AbelianVariety.prod (trivial K))).dim = 0 := by
      change ((B :: L').foldr AbelianVariety.prod (trivial K)).dim = 0
      rw [AreIsogenous.dim_eq hisog, h0]
    rw [dim_prod, ← finrank_tangentSpace_eq_dim B,
      ← finrank_tangentSpace_eq_dim (L'.foldr AbelianVariety.prod (trivial K))] at hprod0
    have hnat : Module.finrank K B.TangentSpace +
        Module.finrank K (L'.foldr AbelianVariety.prod (trivial K)).TangentSpace = 0 := by
      exact_mod_cast hprod0
    exact IsSimple.dim_ne_zero (hL B (List.mem_cons_self ..)).1
      (by rw [← finrank_tangentSpace_eq_dim B, show Module.finrank K B.TangentSpace = 0 by omega]
          rfl)

/-- Every abelian variety satisfying `IsPotentiallyProductGL2Type` has nonzero dimension. -/
theorem IsPotentiallyProductGL2Type.dim_ne_zero {A : AbelianVariety K}
    (hA : IsPotentiallyProductGL2Type A) : A.dim ≠ 0 := by
  obtain ⟨L, _, _, _, hL⟩ := hA
  rw [← show (A.baseChange L).dim = A.dim by
    rw [baseChange_dim, dim_def]
    exact TauCeti.AlgebraicGeometry.topologicalKrullDim_pullback_Spec_map_of_field A.toOver.hom]
  exact hL.dim_ne_zero

/-- Every simple abelian variety of $\mathrm{GL}_2$-type satisfies `IsProductGL2Type`. -/
theorem IsGL2Type.isProductGL2Type_of_isSimple {A : AbelianVariety K} (hgl2 : IsGL2Type A)
    (hsimp : IsSimple A) : IsProductGL2Type A :=
  ⟨[A], List.cons_ne_nil A [], fun _ hB ↦ (List.mem_singleton.mp hB) ▸ ⟨hsimp, hgl2⟩,
    AreIsogenous.of_iso (prodTrivialIso A)⟩

/-- `IsProductGL2Type` is preserved along any isogeny `A ⟶ B`. -/
theorem AreIsogenous.isProductGL2Type {A B : AbelianVariety K} (hAB : AreIsogenous A B)
    (hA : IsProductGL2Type A) : IsProductGL2Type B :=
  let ⟨L, hne, hL, hisog⟩ := hA; ⟨L, hne, hL, AreIsogenous.trans hisog hAB⟩

/-- `IsPotentiallyProductGL2Type` is preserved along any isogeny `A ⟶ B`. -/
theorem AreIsogenous.isPotentiallyProductGL2Type {A B : AbelianVariety K} (hAB : AreIsogenous A B)
    (hA : IsPotentiallyProductGL2Type A) : IsPotentiallyProductGL2Type B :=
  let ⟨L, _, _, _, hL⟩ := hA
  ⟨L, inferInstance, inferInstance, inferInstance,
    AreIsogenous.isProductGL2Type (AreIsogenous.baseChange hAB L) hL⟩

/-- `IsProductGL2Type` is closed under binary products of abelian varieties. -/
theorem IsProductGL2Type.prod {A B : AbelianVariety K} (hA : IsProductGL2Type A)
    (hB : IsProductGL2Type B) : IsProductGL2Type (A.prod B) := by
  obtain ⟨L₁, hne₁, hL₁, hisog₁⟩ := hA; obtain ⟨L₂, _, hL₂, hisog₂⟩ := hB
  obtain ⟨f₁, hf₁⟩ := (areIsogenous_iff _ _).mp hisog₁
  obtain ⟨f₂, hf₂⟩ := (areIsogenous_iff _ _).mp hisog₂
  exact ⟨L₁ ++ L₂, List.append_ne_nil_of_left_ne_nil hne₁ L₂,
    fun S hS ↦ (List.mem_append.mp hS).elim (hL₁ S) (hL₂ S),
    AreIsogenous.trans (AreIsogenous.of_iso (foldrProdAppendIso L₁ L₂))
      ((areIsogenous_iff _ _).mpr ⟨prodMap f₁ f₂, isIsogeny_prodMap hf₁ hf₂⟩)⟩

/-- Every `IsProductGL2Type` abelian variety over `K` is `IsPotentiallyProductGL2Type`. -/
theorem IsProductGL2Type.isPotentiallyProductGL2Type {A : AbelianVariety K}
    (hA : IsProductGL2Type A) : IsPotentiallyProductGL2Type A :=
  ⟨K, inferInstance, Algebra.id K, Module.Finite.self K,
    AreIsogenous.isProductGL2Type (AreIsogenous.of_iso (baseChangeSelfIso A).symm) hA⟩

/-- Every elliptic curve `W.toAbelianVariety` over any field `K` satisfies `IsProductGL2Type`. -/
theorem isProductGL2Type_toAbelianVariety (W : WeierstrassCurve K) [W.IsElliptic] :
    IsProductGL2Type W.toAbelianVariety :=
  IsGL2Type.isProductGL2Type_of_isSimple
    (isGL2Type_toAbelianVariety W) (isSimple_toAbelianVariety W)

/-- Every elliptic curve `W.toAbelianVariety` over `K` satisfies `IsPotentiallyProductGL2Type`. -/
theorem isPotentiallyProductGL2Type_toAbelianVariety (W : WeierstrassCurve K) [W.IsElliptic] :
    IsPotentiallyProductGL2Type W.toAbelianVariety :=
  (isProductGL2Type_toAbelianVariety W).isPotentiallyProductGL2Type

/-! #### Scheme-Theoretic Witnesses for `IsProductGL2Type` -/

section
variable (K)
/-- Negative witness: `trivial K` is not `IsProductGL2Type`. -/
theorem not_isProductGL2Type_trivial : ¬ IsProductGL2Type (trivial K) :=
  fun h ↦ h.dim_ne_zero (dim_trivial K)

/-- Negative witness: `trivial K` is not `IsPotentiallyProductGL2Type`. -/
theorem not_isPotentiallyProductGL2Type_trivial : ¬ IsPotentiallyProductGL2Type (trivial K) :=
  fun h ↦ h.dim_ne_zero (dim_trivial K)
end

/-- **Positive and negative scheme-theoretic witnesses over `ℚ`**: for `W : Y^2 = X^3 - X` over `ℚ`
with `E = W.toAbelianVariety`, both `E` and `E.prod E` satisfy `IsProductGL2Type` and
`IsPotentiallyProductGL2Type`, whereas `trivial ℚ` satisfies neither. -/
theorem exists_elliptic_isProductGL2Type_rat :
    let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
    ∃ (hW : W.IsElliptic),
      let E : AbelianVariety ℚ := @WeierstrassCurve.toAbelianVariety ℚ _ W hW
      IsProductGL2Type E ∧ IsProductGL2Type (E.prod E) ∧
      IsPotentiallyProductGL2Type (E.prod E) ∧ ¬ IsProductGL2Type (trivial ℚ) := by
  let W : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩
  have hW : W.IsElliptic := ⟨Ne.isUnit (by
    norm_num [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈])⟩
  have hE : IsProductGL2Type (@WeierstrassCurve.toAbelianVariety ℚ _ W hW) :=
    @isProductGL2Type_toAbelianVariety ℚ _ W hW
  exact ⟨hW, hE, hE.prod hE, (hE.prod hE).isPotentiallyProductGL2Type,
    not_isProductGL2Type_trivial ℚ⟩

end
end PaperLib.AlgebraicGeometry.AbelianVariety
end ProductGL2TypeSection
