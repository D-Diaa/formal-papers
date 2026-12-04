module

public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Hom
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.StdBasis

/-!
# PEL Unitary Polarization Pairings, Split-Prime Idempotents, and Connected–Étale Isotropic Duality

Linear-algebraic and Dieudonné-theoretic polarization duality for the ordinary Igusa tower and
Serre–Tate formal torus coordinates on unitary PEL Shimura varieties at split primes (H. Hida,
*p-Adic Automorphic Forms on Shimura Varieties*, Springer, 2004, Sections 6.3 and 8.1, and K.-W.
Lan, *Arithmetic Compactifications of PEL-Type Shimura Varieties*, LMS Monographs 36, 2013,
Chapter 1 and Section 5.2): Dieudonné-compatible alternating polarizations, slope-piece total
isotropy and perfect connected–étale duality, split-prime Rosati-switched idempotents and signature
`(a, b) ↔ (b, a)` rank exchange, contragredient `GL_a(R) × GL_b(R)` Levi stabilizer on
`StdPelSpace R a b`, and `(2, 1)` arithmetic witnesses over `ZMod 9` and `ℤ` plus sharpness.

## Main declarations

* `IsDieudonnePolarization`, `IsTotallyIsotropicOn`, `etale_isTotallyIsotropicOn`,
  `connected_isTotallyIsotropicOn`, `connEtalePairing`, `etaleConnPairing`,
  `bijective_bilinForm_iff_bijective_connEtalePairing`
* `pelMinusIdempotent`, `IsSplitPelIdempotent`, `etaleMinusFinEquiv`, `etalePlusFinEquiv`,
  `finrank_pelIdempotent_balance`
* `StdPelSpace`, `stdPelBilinForm`, `pelLeviMatrix`, `pelLeviIsometryEquiv`,
  `exists_unique_pelLevi_of_stabilizer`, `zmodNinePelWitness_dieudonne_and_isotropy`,
  `intPelWitness_unimodular_and_rank_exchange`, `exists_nonbalanced_ranks_without_rosati_switch`

## Source correspondence

* Companion TeX file `PelPolarizationDuality.tex` (`\label{sec:pel-pol-duality}`):
  * `\label{def:pel-pol-dieudonne}`: `IsDieudonnePolarization`, `IsTotallyIsotropicOn`
  * `\label{prop:pel-pol-iterated-adj}`: `IsDieudonnePolarization.skew`,
    `IsDieudonnePolarization.verschiebung_frob_adj`, `IsDieudonnePolarization.symm`,
    `IsDieudonnePolarization.pow_frob_verschiebung_adj`,
    `IsDieudonnePolarization.pow_verschiebung_frob_adj`, `IsDieudonnePolarization.pow`
  * `\label{thm:pel-pol-slope-isotropy}`: `etale_isTotallyIsotropicOn`,
    `connected_isTotallyIsotropicOn`, `etale_isTotallyIsotropicOn_of_frobEquiv`
  * `\label{def:pel-pol-conn-etale-pairing}`, `\label{thm:pel-pol-conn-etale-perfect}`:
    `connEtalePairing`, `etaleConnPairing`, `bijective_bilinForm_iff_connEtale_and_etaleConn`,
    `bijective_bilinForm_iff_bijective_connEtalePairing`, `connEtaleLinearEquiv`,
    `etaleConnLinearEquiv`
  * `\label{def:pel-pol-split-idempotent}`, `\label{prop:pel-pol-eigenspace-isotropy}`:
    `pelMinusIdempotent`, `IsSplitPelIdempotent`, `etalePlusSubmodule`, `etaleMinusSubmodule`,
    `connPlusSubmodule`, `connMinusSubmodule`, `pelMinusIdempotent_adj`,
    `range_ePlus_isTotallyIsotropicOn`, `range_pelMinusIdempotent_isTotallyIsotropicOn`,
    `isCompl_range_pelIdempotents`, `ordinaryPelFourfoldEquiv`
  * `\label{thm:pel-pol-signature-exchange}`: `connPlusEtaleMinusPairing`,
    `connMinusEtalePlusPairing`, `connPlusDualEtaleMinusEquiv`, `connMinusDualEtalePlusEquiv`,
    `etaleMinusDualConnPlusEquiv`, `etalePlusDualConnMinusEquiv`, `etaleMinusFinEquiv`,
    `etalePlusFinEquiv`, `rangePlusFinEquiv`, `rangeMinusFinEquiv`,
    `finrank_pelIdempotent_balance`
  * `\label{def:pel-pol-std-levi}`, `\label{thm:pel-pol-levi-stabilizer}`: `StdPelSpace`,
    `stdPelBilinForm`, `stdPelIdempotentPlus`, `stdPelFrob`, `stdPelVerschiebung`, `pelLeviMatrix`,
    `pelLeviLinearEquiv`, `pelLeviIsometryEquiv`, `stdPelBilinForm_isDieudonnePolarization`,
    `stdPelIdempotentPlus_isSplitPelIdempotent`, `stdPelBilinForm_bijective`,
    `pelLeviIsometryEquiv_commutes_idempotent`, `pelLeviIsometryEquiv_stabilizes_submodules`,
    `pelLeviIsometryEquiv_injective`, `exists_unique_pelLevi_of_stabilizer`
  * `\label{prop:pel-pol-witnesses}`, `\label{thm:pel-pol-nonswitched-counterexample}`:
    `zmodNinePelWitness_dieudonne_and_isotropy`, `zmodNinePelWitness_rank_exchange`,
    `intPelWitness_unimodular_and_rank_exchange`, `nonSwitchedPelBilinForm`,
    `exists_nonbalanced_ranks_without_rosati_switch`
-/

@[expose] public section

open scoped Matrix

namespace UnitaryShimura.OrdinaryIgusaTrivialization.PelPolarizationDuality

/-! ### 1. Dieudonné-Compatible Alternating Polarizations and Iterated Adjointness -/

section DieudonnePolarization

variable {R : Type*} [CommRing R] {D : Type*} [AddCommGroup D] [Module R D]

/-- A bilinear form `B` is a **Dieudonné-compatible alternating polarization** for `(F, V)` if
`B` is alternating and `∀ x y, B (F x) y = B x (V y)` (`\label{def:pel-pol-dieudonne}`). -/
def IsDieudonnePolarization (B : LinearMap.BilinForm R D) (F V : D →ₗ[R] D) : Prop :=
  B.IsAlt ∧ ∀ x y : D, B (F x) y = B x (V y)

/-- Definitional unfolding of `IsDieudonnePolarization`. -/
theorem isDieudonnePolarization_def (B : LinearMap.BilinForm R D) (F V : D →ₗ[R] D) :
    IsDieudonnePolarization B F V ↔ B.IsAlt ∧ ∀ x y : D, B (F x) y = B x (V y) := Iff.rfl

/-- An `R`-submodule `S ≤ D` is **totally isotropic** under `B` if `B x y = 0` for all `x, y ∈ S`
(`\label{def:pel-pol-dieudonne}`). -/
def IsTotallyIsotropicOn (B : LinearMap.BilinForm R D) (S : Submodule R D) : Prop :=
  ∀ ⦃x : D⦄, x ∈ S → ∀ ⦃y : D⦄, y ∈ S → B x y = 0

/-- Definitional unfolding of `IsTotallyIsotropicOn`. -/
theorem isTotallyIsotropicOn_def (B : LinearMap.BilinForm R D) (S : Submodule R D) :
    IsTotallyIsotropicOn B S ↔ ∀ ⦃x : D⦄, x ∈ S → ∀ ⦃y : D⦄, y ∈ S → B x y = 0 := Iff.rfl

/-- Total isotropy is inherited by submodules `S₁ ≤ S₂`. -/
theorem IsTotallyIsotropicOn.mono {B : LinearMap.BilinForm R D} {S₁ S₂ : Submodule R D}
    (hS : IsTotallyIsotropicOn B S₂) (hle : S₁ ≤ S₂) : IsTotallyIsotropicOn B S₁ :=
  fun _x hx _y hy ↦ hS (hle hx) (hle hy)

namespace IsDieudonnePolarization

variable {B : LinearMap.BilinForm R D} {F V : D →ₗ[R] D}

/-- Extraction of `B.IsAlt` from `IsDieudonnePolarization B F V`. -/
theorem isAlt (h : IsDieudonnePolarization B F V) : B.IsAlt := h.1

/-- Diagonal vanishing `B x x = 0` for a Dieudonné-compatible alternating polarization. -/
theorem self_eq_zero (h : IsDieudonnePolarization B F V) (x : D) : B x x = 0 :=
  h.1.self_eq_zero x

/-- Frobenius–Verschiebung adjointness `B (F x) y = B x (V y)`. -/
theorem frob_verschiebung_adj (h : IsDieudonnePolarization B F V) (x y : D) :
    B (F x) y = B x (V y) := h.2 x y

/-- Skew-symmetry `B x y = -B y x` (`\label{prop:pel-pol-iterated-adj}`). -/
theorem skew (h : IsDieudonnePolarization B F V) (x y : D) : B x y = -B y x :=
  (h.1.neg_eq y x).symm

/-- Reverse adjointness `B (V x) y = B x (F y)` (`\label{prop:pel-pol-iterated-adj}`). -/
theorem verschiebung_frob_adj (h : IsDieudonnePolarization B F V) (x y : D) :
    B (V x) y = B x (F y) := by
  calc
    B (V x) y = -B y (V x) := h.skew (V x) y
    _ = -B (F y) x := by rw [h.frob_verschiebung_adj y x]
    _ = B x (F y) := by rw [h.skew (F y) x, neg_neg]

/-- Swapping `(F, V)` preserves `IsDieudonnePolarization` (`\label{prop:pel-pol-iterated-adj}`). -/
theorem symm (h : IsDieudonnePolarization B F V) : IsDieudonnePolarization B V F :=
  ⟨h.1, h.verschiebung_frob_adj⟩

/-- Iterated adjointness `B ((F ^ n) x) y = B x ((V ^ n) y)`
(`\label{prop:pel-pol-iterated-adj}`). -/
theorem pow_frob_verschiebung_adj (h : IsDieudonnePolarization B F V) (n : ℕ) (x y : D) :
    B ((F ^ n) x) y = B x ((V ^ n) y) := by
  induction n generalizing x y with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ']
    exact (ih (F x) y).trans (h.frob_verschiebung_adj x ((V ^ k) y))

/-- Iterated reverse adjointness `B ((V ^ n) x) y = B x ((F ^ n) y)`
(`\label{prop:pel-pol-iterated-adj}`). -/
theorem pow_verschiebung_frob_adj (h : IsDieudonnePolarization B F V) (n : ℕ) (x y : D) :
    B ((V ^ n) x) y = B x ((F ^ n) y) :=
  h.symm.pow_frob_verschiebung_adj n x y

/-- Passing to `(F ^ n, V ^ n)` preserves `IsDieudonnePolarization`
(`\label{prop:pel-pol-iterated-adj}`). -/
theorem pow (h : IsDieudonnePolarization B F V) (n : ℕ) :
    IsDieudonnePolarization B (F ^ n) (V ^ n) :=
  ⟨h.1, h.pow_frob_verschiebung_adj n⟩

end IsDieudonnePolarization

/-! ### 2. Slope-Piece Total Isotropy and Perfect Connected–Étale Duality -/

private lemma exists_pow_eq_of_surjectiveOn {f : D →ₗ[R] D} {S : Submodule R D}
    (hSurj : ∀ x ∈ S, ∃ x₀ ∈ S, f x₀ = x) (n : ℕ) :
    ∀ x ∈ S, ∃ xₙ ∈ S, (f ^ n) xₙ = x := by
  induction n with
  | zero => exact fun x hx ↦ ⟨x, hx, rfl⟩
  | succ k ih =>
    intro x hx
    obtain ⟨xₖ, hxₖ, hfk⟩ := ih x hx
    obtain ⟨x₀, hx₀, hf₀⟩ := hSurj xₖ hxₖ
    refine ⟨x₀, hx₀, ?_⟩
    rw [pow_succ]
    change (f ^ k) (f x₀) = x
    rw [hf₀, hfk]

/-- **Étale total isotropy**: if `F` is surjective on `E ≤ D` and `V ^ n` vanishes on `E`, then
`E` is totally isotropic under `B` (`\label{thm:pel-pol-slope-isotropy}`). -/
theorem etale_isTotallyIsotropicOn {B : LinearMap.BilinForm R D} {F V : D →ₗ[R] D}
    (hPol : IsDieudonnePolarization B F V) {E : Submodule R D} {n : ℕ}
    (hSurj : ∀ x ∈ E, ∃ x₀ ∈ E, F x₀ = x) (hNil : ∀ y ∈ E, (V ^ n) y = 0) :
    IsTotallyIsotropicOn B E := by
  intro x hx y hy
  obtain ⟨xₙ, _hxₙ, hFn⟩ := exists_pow_eq_of_surjectiveOn hSurj n x hx
  rw [← hFn, hPol.pow_frob_verschiebung_adj n xₙ y, hNil y hy, map_zero]

private lemma pow_verschiebung_eq_pow_smul_of_frobEquiv {V : D →ₗ[R] D} {E : Submodule R D}
    (φ : E ≃ₗ[R] E) (ϖ : R) (hV : ∀ y : E, V y.1 = ϖ • (φ.symm y).1) (k : ℕ) (y : E) :
    (V ^ k) y.1 = (ϖ ^ k) • ((φ.symm.toLinearMap ^ k) y).1 := by
  induction k generalizing y with
  | zero => simp
  | succ m ih =>
    have hVm : V y.1 = (ϖ • φ.symm y).1 := by rw [hV y, Submodule.coe_smul]
    rw [pow_succ, pow_succ]
    change (V ^ m) (V y.1) = (ϖ ^ m * ϖ) • ((φ.symm.toLinearMap ^ m) (φ.symm y)).1
    rw [hVm, ih (ϖ • φ.symm y), map_smul, Submodule.coe_smul, smul_smul]

/-- **Étale total isotropy under invertible Frobenius and `ϖ ^ n = 0`**
(`\label{thm:pel-pol-slope-isotropy}`). -/
theorem etale_isTotallyIsotropicOn_of_frobEquiv {B : LinearMap.BilinForm R D} {F V : D →ₗ[R] D}
    (hPol : IsDieudonnePolarization B F V) {E : Submodule R D}
    (φ : E ≃ₗ[R] E) (hF : ∀ x : E, F x.1 = (φ x).1)
    {ϖ : R} (hV : ∀ y : E, V y.1 = ϖ • (φ.symm y).1) {n : ℕ} (hϖ : ϖ ^ n = 0) :
    IsTotallyIsotropicOn B E := by
  refine etale_isTotallyIsotropicOn hPol (n := n) (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · refine ⟨(φ.symm ⟨x, hx⟩).1, (φ.symm ⟨x, hx⟩).2, ?_⟩
    rw [hF (φ.symm ⟨x, hx⟩), φ.apply_symm_apply]
  · rw [pow_verschiebung_eq_pow_smul_of_frobEquiv φ ϖ hV n ⟨y, hy⟩, hϖ, zero_smul]

/-- **Connected total isotropy**: if `V` is surjective on `C ≤ D` and `F ^ n` vanishes on `C`,
then `C` is totally isotropic under `B` (`\label{thm:pel-pol-slope-isotropy}`). -/
theorem connected_isTotallyIsotropicOn {B : LinearMap.BilinForm R D} {F V : D →ₗ[R] D}
    (hPol : IsDieudonnePolarization B F V) {C : Submodule R D} {n : ℕ}
    (hSurj : ∀ x ∈ C, ∃ x₀ ∈ C, V x₀ = x) (hNil : ∀ y ∈ C, (F ^ n) y = 0) :
    IsTotallyIsotropicOn B C :=
  etale_isTotallyIsotropicOn hPol.symm hSurj hNil

/-- Induced **connected–étale duality pairing** `C →ₗ[R] Module.Dual R E` (`c ↦ (e ↦ B c e)`)
(`\label{def:pel-pol-conn-etale-pairing}`). -/
def connEtalePairing (B : LinearMap.BilinForm R D) (E C : Submodule R D) :
    C →ₗ[R] Module.Dual R E :=
  B.compl₁₂ C.subtype E.subtype

/-- Evaluation of `connEtalePairing` on `(c : C)` and `(e : E)`. -/
@[scoped simp]
theorem connEtalePairing_apply (B : LinearMap.BilinForm R D) (E C : Submodule R D)
    (c : C) (e : E) : connEtalePairing B E C c e = B c.1 e.1 := rfl

/-- Induced **étale–connected duality pairing** `E →ₗ[R] Module.Dual R C` (`e ↦ (c ↦ B e c)`)
(`\label{def:pel-pol-conn-etale-pairing}`). -/
def etaleConnPairing (B : LinearMap.BilinForm R D) (E C : Submodule R D) :
    E →ₗ[R] Module.Dual R C :=
  B.compl₁₂ E.subtype C.subtype

/-- Evaluation of `etaleConnPairing` on `(e : E)` and `(c : C)`. -/
@[scoped simp]
theorem etaleConnPairing_apply (B : LinearMap.BilinForm R D) (E C : Submodule R D)
    (e : E) (c : C) : etaleConnPairing B E C e c = B e.1 c.1 := rfl

/-- Skew-transpose identity relating `etaleConnPairing` to `connEtalePairing`. -/
theorem etaleConnPairing_eq_neg_transpose_comp_eval {B : LinearMap.BilinForm R D}
    (hAlt : B.IsAlt) (E C : Submodule R D) :
    etaleConnPairing B E C =
      -(Module.Dual.transpose (R := R) (connEtalePairing B E C)).comp (Module.Dual.eval R E) := by
  ext e c
  simp only [etaleConnPairing_apply, LinearMap.neg_apply, LinearMap.coe_comp, Function.comp_apply,
    Module.Dual.transpose_apply, Module.Dual.eval_apply, connEtalePairing_apply]
  exact (hAlt.neg_eq c.1 e.1).symm

private lemma dualDecomp_comp_bilin_comp_prodEquiv {B : LinearMap.BilinForm R D}
    {E C : Submodule R D} (hEC : IsCompl E C)
    (hE : IsTotallyIsotropicOn B E) (hC : IsTotallyIsotropicOn B C) (ec : E × C) :
    (LinearMap.ofIsComplProdEquiv hEC).symm (B (E.prodEquivOfIsCompl C hEC ec)) =
      (connEtalePairing B E C ec.2, etaleConnPairing B E C ec.1) := by
  ext x
  · change B (ec.1.1 + ec.2.1) x.1 = B ec.2.1 x.1
    rw [map_add, LinearMap.add_apply, hE ec.1.2 x.2, zero_add]
  · change B (ec.1.1 + ec.2.1) x.1 = B ec.1.1 x.1
    rw [map_add, LinearMap.add_apply, hC ec.2.2 x.2, add_zero]

private lemma bijective_swapProdMap {X₁ X₂ Y₁ Y₂ : Type*}
    [Zero X₁] [Zero X₂] [Zero Y₁] [Zero Y₂] (f : X₂ → Y₁) (g : X₁ → Y₂) :
    Function.Bijective (fun p : X₁ × X₂ ↦ (f p.2, g p.1)) ↔
      Function.Bijective f ∧ Function.Bijective g := by
  constructor
  · rintro ⟨hinj, hsurj⟩
    refine ⟨⟨fun c₁ c₂ hc ↦ ?_, fun y₁ ↦ ?_⟩, ⟨fun e₁ e₂ he ↦ ?_, fun y₂ ↦ ?_⟩⟩
    · exact congrArg Prod.snd (hinj (a₁ := (0, c₁)) (a₂ := (0, c₂)) (Prod.ext hc rfl))
    · obtain ⟨⟨_x₁, x₂⟩, hp⟩ := hsurj (y₁, 0)
      exact ⟨x₂, congrArg Prod.fst hp⟩
    · exact congrArg Prod.fst (hinj (a₁ := (e₁, 0)) (a₂ := (e₂, 0)) (Prod.ext rfl he))
    · obtain ⟨⟨x₁, _x₂⟩, hp⟩ := hsurj (0, y₂)
      exact ⟨x₁, congrArg Prod.snd hp⟩
  · rintro ⟨⟨hf_inj, hf_surj⟩, ⟨hg_inj, hg_surj⟩⟩
    refine ⟨fun ⟨_e₁, _c₁⟩ ⟨_e₂, _c₂⟩ h ↦
      Prod.ext (hg_inj (congrArg Prod.snd h)) (hf_inj (congrArg Prod.fst h)), ?_⟩
    rintro ⟨y₁, y₂⟩
    obtain ⟨c, hc⟩ := hf_surj y₁
    obtain ⟨e, he⟩ := hg_surj y₂
    exact ⟨(e, c), Prod.ext hc he⟩

/-- **Two-sided perfect connected–étale duality equivalence** on `D = E ⊕ C`
(`\label{thm:pel-pol-conn-etale-perfect}`). -/
theorem bijective_bilinForm_iff_connEtale_and_etaleConn {B : LinearMap.BilinForm R D}
    {E C : Submodule R D} (hEC : IsCompl E C)
    (hE : IsTotallyIsotropicOn B E) (hC : IsTotallyIsotropicOn B C) :
    Function.Bijective (B : D →ₗ[R] Module.Dual R D) ↔
      Function.Bijective (connEtalePairing B E C) ∧
        Function.Bijective (etaleConnPairing B E C) := by
  let eDom : (E × C) ≃ₗ[R] D := E.prodEquivOfIsCompl C hEC
  let eCod : Module.Dual R D ≃ₗ[R] (Module.Dual R E × Module.Dual R C) :=
    (LinearMap.ofIsComplProdEquiv hEC).symm
  have hcomp : ((eCod : Module.Dual R D → _) ∘ ((B : D → _) ∘ (eDom : E × C → D))) =
      (fun p : E × C ↦ (connEtalePairing B E C p.2, etaleConnPairing B E C p.1)) :=
    funext (dualDecomp_comp_bilin_comp_prodEquiv hEC hE hC)
  have hbij : Function.Bijective
        ((eCod : Module.Dual R D → _) ∘ ((B : D → _) ∘ (eDom : E × C → D))) ↔
      Function.Bijective (B : D →ₗ[R] Module.Dual R D) :=
    (eCod.bijective.of_comp_iff' ((B : D → _) ∘ (eDom : E × C → D))).trans
      (eDom.bijective.of_comp_iff (B : D → Module.Dual R D))
  rw [← hbij, hcomp]
  exact bijective_swapProdMap (connEtalePairing B E C) (etaleConnPairing B E C)

/-- Canonical `R`-linear isomorphism `C ≃ₗ[R] Module.Dual R E` from a perfect bilinear form `B` on
`D = E ⊕ C` (`\label{thm:pel-pol-conn-etale-perfect}`). -/
noncomputable def connEtaleLinearEquiv {B : LinearMap.BilinForm R D}
    {E C : Submodule R D} (hEC : IsCompl E C) (hE : IsTotallyIsotropicOn B E)
    (hC : IsTotallyIsotropicOn B C) (hBij : Function.Bijective (B : D →ₗ[R] Module.Dual R D)) :
    C ≃ₗ[R] Module.Dual R E :=
  LinearEquiv.ofBijective (connEtalePairing B E C)
    ((bijective_bilinForm_iff_connEtale_and_etaleConn hEC hE hC).mp hBij).1

/-- Evaluation of `connEtaleLinearEquiv`. -/
@[scoped simp]
theorem connEtaleLinearEquiv_apply {B : LinearMap.BilinForm R D}
    {E C : Submodule R D} (hEC : IsCompl E C) (hE : IsTotallyIsotropicOn B E)
    (hC : IsTotallyIsotropicOn B C) (hBij : Function.Bijective (B : D →ₗ[R] Module.Dual R D))
    (c : C) (e : E) : connEtaleLinearEquiv hEC hE hC hBij c e = B c.1 e.1 := rfl

/-- Canonical `R`-linear isomorphism `E ≃ₗ[R] Module.Dual R C` from a perfect bilinear form `B` on
`D = E ⊕ C` (`\label{thm:pel-pol-conn-etale-perfect}`). -/
noncomputable def etaleConnLinearEquiv {B : LinearMap.BilinForm R D}
    {E C : Submodule R D} (hEC : IsCompl E C) (hE : IsTotallyIsotropicOn B E)
    (hC : IsTotallyIsotropicOn B C) (hBij : Function.Bijective (B : D →ₗ[R] Module.Dual R D)) :
    E ≃ₗ[R] Module.Dual R C :=
  LinearEquiv.ofBijective (etaleConnPairing B E C)
    ((bijective_bilinForm_iff_connEtale_and_etaleConn hEC hE hC).mp hBij).2

/-- Evaluation of `etaleConnLinearEquiv`. -/
@[scoped simp]
theorem etaleConnLinearEquiv_apply {B : LinearMap.BilinForm R D}
    {E C : Submodule R D} (hEC : IsCompl E C) (hE : IsTotallyIsotropicOn B E)
    (hC : IsTotallyIsotropicOn B C) (hBij : Function.Bijective (B : D →ₗ[R] Module.Dual R D))
    (e : E) (c : C) : etaleConnLinearEquiv hEC hE hC hBij e c = B e.1 c.1 := rfl

/-- Dual-space `R`-linear equivalence `Module.Dual R M₂ ≃ₗ[R] Module.Dual R M₁` induced by
`e : M₁ ≃ₗ[R] M₂`. -/
def dualTransposeLinearEquiv {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] (e : M₁ ≃ₗ[R] M₂) :
    Module.Dual R M₂ ≃ₗ[R] Module.Dual R M₁ where
  toLinearMap := Module.Dual.transpose (R := R) e.toLinearMap
  invFun := Module.Dual.transpose (R := R) e.symm.toLinearMap
  left_inv φ := LinearMap.ext fun m₂ ↦ congrArg φ (e.apply_symm_apply m₂)
  right_inv ψ := LinearMap.ext fun m₁ ↦ congrArg ψ (e.symm_apply_apply m₁)

/-- **Perfect connected–étale duality over a reflexive étale piece**: when `B` is alternating,
`D = E ⊕ C` with `E, C` totally isotropic, and `Module.IsReflexive R E` holds, `B` is bijective if
and only if `connEtalePairing B E C` is bijective (`\label{thm:pel-pol-conn-etale-perfect}`). -/
theorem bijective_bilinForm_iff_bijective_connEtalePairing {B : LinearMap.BilinForm R D}
    (hAlt : B.IsAlt) {E C : Submodule R D} [Module.IsReflexive R E] (hEC : IsCompl E C)
    (hE : IsTotallyIsotropicOn B E) (hC : IsTotallyIsotropicOn B C) :
    Function.Bijective (B : D →ₗ[R] Module.Dual R D) ↔
      Function.Bijective (connEtalePairing B E C) := by
  rw [bijective_bilinForm_iff_connEtale_and_etaleConn hEC hE hC]
  refine ⟨And.left, fun hCE ↦ ⟨hCE, ?_⟩⟩
  rw [etaleConnPairing_eq_neg_transpose_comp_eval hAlt E C]
  let eCE : C ≃ₗ[R] Module.Dual R E := LinearEquiv.ofBijective (connEtalePairing B E C) hCE
  have hTr : Function.Bijective (Module.Dual.transpose (R := R) (connEtalePairing B E C)) :=
    (dualTransposeLinearEquiv eCE).bijective
  exact (Equiv.neg (Module.Dual R C)).bijective.comp (hTr.comp (Module.bijective_dual_eval R E))

end DieudonnePolarization

/-! ### 3. Split-Prime PEL Idempotents, Rosati Switching, and Signature `(a, b)` Rank Exchange -/

section SplitPelIdempotents

variable {R : Type*} [CommRing R] {D : Type*} [AddCommGroup D] [Module R D]

/-- Complementary PEL endomorphism `e⁻ := id - e⁺` (`\label{def:pel-pol-split-idempotent}`). -/
def pelMinusIdempotent (ePlus : D →ₗ[R] D) : D →ₗ[R] D := LinearMap.id - ePlus

/-- Evaluation of `pelMinusIdempotent ePlus` at `x : D`. -/
@[scoped simp]
theorem pelMinusIdempotent_apply (ePlus : D →ₗ[R] D) (x : D) :
    pelMinusIdempotent ePlus x = x - ePlus x := rfl

/-- Double complementation gives `pelMinusIdempotent (pelMinusIdempotent ePlus) = ePlus`. -/
@[scoped simp]
theorem pelMinusIdempotent_pelMinusIdempotent (ePlus : D →ₗ[R] D) :
    pelMinusIdempotent (pelMinusIdempotent ePlus) = ePlus := by
  ext x
  simp [pelMinusIdempotent]

/-- Split-prime PEL idempotent condition: `ePlus ∘ ePlus = ePlus` and Rosati conjugation switching
`∀ x y, B (ePlus x) y = B x (pelMinusIdempotent ePlus y)`
(`\label{def:pel-pol-split-idempotent}`). -/
def IsSplitPelIdempotent (B : LinearMap.BilinForm R D) (ePlus : D →ₗ[R] D) : Prop :=
  ePlus.comp ePlus = ePlus ∧ ∀ x y : D, B (ePlus x) y = B x (pelMinusIdempotent ePlus y)

/-- Definitional unfolding of `IsSplitPelIdempotent`. -/
theorem isSplitPelIdempotent_def (B : LinearMap.BilinForm R D) (ePlus : D →ₗ[R] D) :
    IsSplitPelIdempotent B ePlus ↔
      ePlus.comp ePlus = ePlus ∧ ∀ x y : D, B (ePlus x) y = B x (pelMinusIdempotent ePlus y) :=
  Iff.rfl

private lemma idempotent_apply_apply {ePlus : D →ₗ[R] D} (he : ePlus.comp ePlus = ePlus) (x : D) :
    ePlus (ePlus x) = ePlus x := LinearMap.congr_fun he x

/-- Orthogonality `pelMinusIdempotent ePlus ∘ ePlus = 0` for an idempotent `ePlus`. -/
theorem pelMinusIdempotent_comp_eq_zero {ePlus : D →ₗ[R] D} (he : ePlus.comp ePlus = ePlus) :
    (pelMinusIdempotent ePlus).comp ePlus = 0 := by
  ext x
  simp only [LinearMap.coe_comp, Function.comp_apply, pelMinusIdempotent_apply,
    idempotent_apply_apply he x, sub_self, LinearMap.zero_apply]

/-- Idempotence of `pelMinusIdempotent ePlus` whenever `ePlus` is idempotent. -/
theorem pelMinusIdempotent_comp_self {ePlus : D →ₗ[R] D} (he : ePlus.comp ePlus = ePlus) :
    (pelMinusIdempotent ePlus).comp (pelMinusIdempotent ePlus) = pelMinusIdempotent ePlus := by
  ext x
  simp only [LinearMap.coe_comp, Function.comp_apply, pelMinusIdempotent_apply, map_sub,
    idempotent_apply_apply he x, sub_self, sub_zero]

/-- Characterization of `LinearMap.range ePlus` as `{x | ePlus x = x}`. -/
theorem mem_range_idempotent_iff {ePlus : D →ₗ[R] D} (he : ePlus.comp ePlus = ePlus) (x : D) :
    x ∈ LinearMap.range ePlus ↔ ePlus x = x :=
  ⟨fun ⟨y, hy⟩ ↦ hy ▸ idempotent_apply_apply he y, fun hx ↦ ⟨x, hx⟩⟩

/-- Characterization of `LinearMap.range (pelMinusIdempotent ePlus)` as `{x | ePlus x = 0}`. -/
theorem mem_range_pelMinusIdempotent_iff {ePlus : D →ₗ[R] D}
    (he : ePlus.comp ePlus = ePlus) (x : D) :
    x ∈ LinearMap.range (pelMinusIdempotent ePlus) ↔ ePlus x = 0 := by
  rw [mem_range_idempotent_iff (pelMinusIdempotent_comp_self he), pelMinusIdempotent_apply,
    sub_eq_self]

/-- Direct-sum complementarity `D = range ePlus ⊕ range (pelMinusIdempotent ePlus)`
(`\label{prop:pel-pol-eigenspace-isotropy}`). -/
theorem isCompl_range_pelIdempotents {ePlus : D →ₗ[R] D} (he : ePlus.comp ePlus = ePlus) :
    IsCompl (LinearMap.range ePlus) (LinearMap.range (pelMinusIdempotent ePlus)) := by
  refine IsCompl.of_eq ?_ ?_
  · ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot, mem_range_idempotent_iff he,
      mem_range_pelMinusIdempotent_iff he]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.symm.trans h2, fun hx ↦ ⟨hx ▸ map_zero ePlus, hx ▸ map_zero ePlus⟩⟩
  · ext x
    simp only [Submodule.mem_top, iff_true]
    have hx : ePlus x + pelMinusIdempotent ePlus x = x := by simp [pelMinusIdempotent]
    exact hx ▸ Submodule.add_mem_sup (LinearMap.mem_range_self ePlus x)
      (LinearMap.mem_range_self (pelMinusIdempotent ePlus) x)

/-- Reverse Rosati switching `B (pelMinusIdempotent ePlus x) y = B x (ePlus y)`
(`\label{prop:pel-pol-eigenspace-isotropy}`). -/
theorem pelMinusIdempotent_adj {B : LinearMap.BilinForm R D} {ePlus : D →ₗ[R] D}
    (hRos : ∀ x y : D, B (ePlus x) y = B x (pelMinusIdempotent ePlus y)) (x y : D) :
    B (pelMinusIdempotent ePlus x) y = B x (ePlus y) := by
  rw [pelMinusIdempotent_apply, map_sub, LinearMap.sub_apply, hRos x y,
    pelMinusIdempotent_apply, map_sub, sub_sub_cancel]

/-- Symmetry of `IsSplitPelIdempotent` under `ePlus ↦ pelMinusIdempotent ePlus`. -/
theorem IsSplitPelIdempotent.pelMinus {B : LinearMap.BilinForm R D} {ePlus : D →ₗ[R] D}
    (h : IsSplitPelIdempotent B ePlus) : IsSplitPelIdempotent B (pelMinusIdempotent ePlus) := by
  refine ⟨pelMinusIdempotent_comp_self h.1, fun x y ↦ ?_⟩
  rw [pelMinusIdempotent_pelMinusIdempotent, pelMinusIdempotent_adj h.2 x y]

/-- **Total isotropy of `LinearMap.range ePlus`** (`\label{prop:pel-pol-eigenspace-isotropy}`). -/
theorem range_ePlus_isTotallyIsotropicOn {B : LinearMap.BilinForm R D} {ePlus : D →ₗ[R] D}
    (h : IsSplitPelIdempotent B ePlus) : IsTotallyIsotropicOn B (LinearMap.range ePlus) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  have hz : pelMinusIdempotent ePlus (ePlus y) = 0 :=
    LinearMap.congr_fun (pelMinusIdempotent_comp_eq_zero h.1) y
  rw [h.2 x (ePlus y), hz, map_zero]

/-- **Total isotropy of `LinearMap.range (pelMinusIdempotent ePlus)`**
(`\label{prop:pel-pol-eigenspace-isotropy}`). -/
theorem range_pelMinusIdempotent_isTotallyIsotropicOn {B : LinearMap.BilinForm R D}
    {ePlus : D →ₗ[R] D} (h : IsSplitPelIdempotent B ePlus) :
    IsTotallyIsotropicOn B (LinearMap.range (pelMinusIdempotent ePlus)) :=
  range_ePlus_isTotallyIsotropicOn h.pelMinus

/-- Plus PEL component `E⁺ := E ⊓ range ePlus` (`\label{def:pel-pol-split-idempotent}`). -/
abbrev etalePlusSubmodule (E : Submodule R D) (ePlus : D →ₗ[R] D) : Submodule R D :=
  E ⊓ LinearMap.range ePlus

/-- Minus PEL component `E⁻ := E ⊓ range eMinus` (`\label{def:pel-pol-split-idempotent}`). -/
abbrev etaleMinusSubmodule (E : Submodule R D) (ePlus : D →ₗ[R] D) : Submodule R D :=
  E ⊓ LinearMap.range (pelMinusIdempotent ePlus)

/-- Plus PEL component `C⁺ := C ⊓ range ePlus` (`\label{def:pel-pol-split-idempotent}`). -/
abbrev connPlusSubmodule (C : Submodule R D) (ePlus : D →ₗ[R] D) : Submodule R D :=
  C ⊓ LinearMap.range ePlus

/-- Minus PEL component `C⁻ := C ⊓ range eMinus` (`\label{def:pel-pol-split-idempotent}`). -/
abbrev connMinusSubmodule (C : Submodule R D) (ePlus : D →ₗ[R] D) : Submodule R D :=
  C ⊓ LinearMap.range (pelMinusIdempotent ePlus)

/-- Direct-sum decomposition `(S ⊓ range ePlus) × (S ⊓ range eMinus) ≃ₗ[R] S` of an
`ePlus`-invariant submodule `S ≤ D`. -/
def invariantSubmodulePelEquiv {S : Submodule R D} {ePlus : D →ₗ[R] D}
    (he : ePlus.comp ePlus = ePlus) (hS : ∀ x ∈ S, ePlus x ∈ S) :
    (↥(S ⊓ LinearMap.range ePlus) × ↥(S ⊓ LinearMap.range (pelMinusIdempotent ePlus))) ≃ₗ[R] S where
  toFun p := ⟨p.1.1 + p.2.1, S.add_mem p.1.2.1 p.2.2.1⟩
  map_add' _ _ := Subtype.ext (add_add_add_comm _ _ _ _)
  map_smul' r p := Subtype.ext (smul_add r p.1.1 p.2.1).symm
  invFun s := (⟨ePlus s.1, ⟨hS s.1 s.2, LinearMap.mem_range_self ePlus s.1⟩⟩,
    ⟨pelMinusIdempotent ePlus s.1,
      ⟨S.sub_mem s.2 (hS s.1 s.2), LinearMap.mem_range_self (pelMinusIdempotent ePlus) s.1⟩⟩)
  left_inv p := by
    have hp1 : ePlus p.1.1 = p.1.1 := (mem_range_idempotent_iff he p.1.1).mp p.1.2.2
    have hp2 : ePlus p.2.1 = 0 := (mem_range_pelMinusIdempotent_iff he p.2.1).mp p.2.2.2
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact (map_add ePlus p.1.1 p.2.1).trans (by rw [hp1, hp2, add_zero])
    · change p.1.1 + p.2.1 - ePlus (p.1.1 + p.2.1) = p.2.1
      rw [map_add, hp1, hp2, add_zero, add_sub_cancel_left]
  right_inv s := Subtype.ext (add_sub_cancel (ePlus s.1) s.1)

/-- Canonical fourfold `R`-linear decomposition `((E⁺ × E⁻) × (C⁺ × C⁻)) ≃ₗ[R] D`
(`\label{prop:pel-pol-eigenspace-isotropy}`). -/
noncomputable def ordinaryPelFourfoldEquiv {E C : Submodule R D} {ePlus : D →ₗ[R] D}
    (hEC : IsCompl E C) (he : ePlus.comp ePlus = ePlus)
    (hE_inv : ∀ x ∈ E, ePlus x ∈ E) (hC_inv : ∀ x ∈ C, ePlus x ∈ C) :
    ((↥(etalePlusSubmodule E ePlus) × ↥(etaleMinusSubmodule E ePlus)) ×
      (↥(connPlusSubmodule C ePlus) × ↥(connMinusSubmodule C ePlus))) ≃ₗ[R] D :=
  ((invariantSubmodulePelEquiv he hE_inv).prodCongr
    (invariantSubmodulePelEquiv he hC_inv)).trans (E.prodEquivOfIsCompl C hEC)

/-- Direct-sum decomposition `(E ⊓ range ePlus) × (C ⊓ range ePlus) ≃ₗ[R] range ePlus`. -/
noncomputable def rangeIdempotentSplitEquiv {E C : Submodule R D} {ePlus : D →ₗ[R] D}
    (hEC : IsCompl E C) (he : ePlus.comp ePlus = ePlus)
    (hE_inv : ∀ x ∈ E, ePlus x ∈ E) (hC_inv : ∀ x ∈ C, ePlus x ∈ C) :
    (↥(E ⊓ LinearMap.range ePlus) × ↥(C ⊓ LinearMap.range ePlus)) ≃ₗ[R]
      ↥(LinearMap.range ePlus) where
  toFun p := ⟨p.1.1 + p.2.1, (LinearMap.range ePlus).add_mem p.1.2.2 p.2.2.2⟩
  map_add' _ _ := Subtype.ext (add_add_add_comm _ _ _ _)
  map_smul' r p := Subtype.ext (smul_add r p.1.1 p.2.1).symm
  invFun u :=
    let ec := (E.prodEquivOfIsCompl C hEC).symm u.1
    (⟨ePlus ec.1.1, ⟨hE_inv ec.1.1 ec.1.2, LinearMap.mem_range_self ePlus ec.1.1⟩⟩,
     ⟨ePlus ec.2.1, ⟨hC_inv ec.2.1 ec.2.2, LinearMap.mem_range_self ePlus ec.2.1⟩⟩)
  left_inv p := by
    have hsymm := (E.prodEquivOfIsCompl C hEC).symm_apply_apply (⟨p.1.1, p.1.2.1⟩, ⟨p.2.1, p.2.2.1⟩)
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · exact (congrArg (fun q : ↥E × ↥C ↦ ePlus q.1.1) hsymm).trans
        ((mem_range_idempotent_iff he p.1.1).mp p.1.2.2)
    · exact (congrArg (fun q : ↥E × ↥C ↦ ePlus q.2.1) hsymm).trans
        ((mem_range_idempotent_iff he p.2.1).mp p.2.2.2)
  right_inv u := Subtype.ext ((map_add ePlus _ _).symm.trans
    ((congrArg ePlus ((E.prodEquivOfIsCompl C hEC).apply_symm_apply u.1)).trans
      ((mem_range_idempotent_iff he u.1).mp u.2)))

/-- Cross-idempotent pairing `C⁺ →ₗ[R] Dual(E⁻)` (`\label{thm:pel-pol-signature-exchange}`). -/
def connPlusEtaleMinusPairing (B : LinearMap.BilinForm R D) (E C : Submodule R D)
    (ePlus : D →ₗ[R] D) :
    ↥(connPlusSubmodule C ePlus) →ₗ[R] Module.Dual R ↥(etaleMinusSubmodule E ePlus) :=
  B.compl₁₂ (connPlusSubmodule C ePlus).subtype (etaleMinusSubmodule E ePlus).subtype

/-- Evaluation of `connPlusEtaleMinusPairing`. -/
@[scoped simp]
theorem connPlusEtaleMinusPairing_apply (B : LinearMap.BilinForm R D) (E C : Submodule R D)
    (ePlus : D →ₗ[R] D) (c : ↥(connPlusSubmodule C ePlus)) (e : ↥(etaleMinusSubmodule E ePlus)) :
    connPlusEtaleMinusPairing B E C ePlus c e = B c.1 e.1 := rfl

/-- Cross-idempotent pairing `C⁻ →ₗ[R] Dual(E⁺)` (`\label{thm:pel-pol-signature-exchange}`). -/
def connMinusEtalePlusPairing (B : LinearMap.BilinForm R D) (E C : Submodule R D)
    (ePlus : D →ₗ[R] D) :
    ↥(connMinusSubmodule C ePlus) →ₗ[R] Module.Dual R ↥(etalePlusSubmodule E ePlus) :=
  B.compl₁₂ (connMinusSubmodule C ePlus).subtype (etalePlusSubmodule E ePlus).subtype

/-- Evaluation of `connMinusEtalePlusPairing`. -/
@[scoped simp]
theorem connMinusEtalePlusPairing_apply (B : LinearMap.BilinForm R D) (E C : Submodule R D)
    (ePlus : D →ₗ[R] D) (c : ↥(connMinusSubmodule C ePlus)) (e : ↥(etalePlusSubmodule E ePlus)) :
    connMinusEtalePlusPairing B E C ePlus c e = B c.1 e.1 := rfl

/-- Cross-idempotent pairing `E⁻ →ₗ[R] Dual(C⁺)` (`\label{thm:pel-pol-signature-exchange}`). -/
def etaleMinusConnPlusPairing (B : LinearMap.BilinForm R D) (E C : Submodule R D)
    (ePlus : D →ₗ[R] D) :
    ↥(etaleMinusSubmodule E ePlus) →ₗ[R] Module.Dual R ↥(connPlusSubmodule C ePlus) :=
  B.compl₁₂ (etaleMinusSubmodule E ePlus).subtype (connPlusSubmodule C ePlus).subtype

/-- Evaluation of `etaleMinusConnPlusPairing`. -/
@[scoped simp]
theorem etaleMinusConnPlusPairing_apply (B : LinearMap.BilinForm R D) (E C : Submodule R D)
    (ePlus : D →ₗ[R] D) (e : ↥(etaleMinusSubmodule E ePlus)) (c : ↥(connPlusSubmodule C ePlus)) :
    etaleMinusConnPlusPairing B E C ePlus e c = B e.1 c.1 := rfl

/-- Cross-idempotent pairing `E⁺ →ₗ[R] Dual(C⁻)` (`\label{thm:pel-pol-signature-exchange}`). -/
def etalePlusConnMinusPairing (B : LinearMap.BilinForm R D) (E C : Submodule R D)
    (ePlus : D →ₗ[R] D) :
    ↥(etalePlusSubmodule E ePlus) →ₗ[R] Module.Dual R ↥(connMinusSubmodule C ePlus) :=
  B.compl₁₂ (etalePlusSubmodule E ePlus).subtype (connMinusSubmodule C ePlus).subtype

/-- Evaluation of `etalePlusConnMinusPairing`. -/
@[scoped simp]
theorem etalePlusConnMinusPairing_apply (B : LinearMap.BilinForm R D) (E C : Submodule R D)
    (ePlus : D →ₗ[R] D) (e : ↥(etalePlusSubmodule E ePlus)) (c : ↥(connMinusSubmodule C ePlus)) :
    etalePlusConnMinusPairing B E C ePlus e c = B e.1 c.1 := rfl

/-- Product-dual `R`-linear equivalence `Dual (M₁ × M₂) ≃ₗ[R] Dual M₁ × Dual M₂`. -/
def prodDualLinearEquiv {M₁ M₂ : Type*} [AddCommMonoid M₁] [Module R M₁]
    [AddCommMonoid M₂] [Module R M₂] :
    Module.Dual R (M₁ × M₂) ≃ₗ[R] (Module.Dual R M₁ × Module.Dual R M₂) where
  toFun ℓ := (ℓ.comp (LinearMap.inl R M₁ M₂), ℓ.comp (LinearMap.inr R M₁ M₂))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := p.1.coprod p.2
  left_inv ℓ := LinearMap.ext fun x ↦ by
    change ℓ (x.1, 0) + ℓ (0, x.2) = ℓ x
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  right_inv _ := Prod.ext (LinearMap.ext fun _ ↦ by simp) (LinearMap.ext fun _ ↦ by simp)

/-- Bijectivity of `connPlusEtaleMinusPairing` and `connMinusEtalePlusPairing` from
`connEtalePairing` under Rosati switching. -/
theorem crossPairing_bijective_of_connEtale {B : LinearMap.BilinForm R D}
    {E C : Submodule R D} {ePlus : D →ₗ[R] D} (hSplit : IsSplitPelIdempotent B ePlus)
    (hE_inv : ∀ x ∈ E, ePlus x ∈ E) (hC_inv : ∀ x ∈ C, ePlus x ∈ C)
    (hBijCE : Function.Bijective (connEtalePairing B E C)) :
    Function.Bijective (connPlusEtaleMinusPairing B E C ePlus) ∧
      Function.Bijective (connMinusEtalePlusPairing B E C ePlus) := by
  let eC := invariantSubmodulePelEquiv hSplit.1 hC_inv
  let eDualE := (dualTransposeLinearEquiv (invariantSubmodulePelEquiv hSplit.1 hE_inv)).trans
    prodDualLinearEquiv
  have hcomp : ((eDualE : Module.Dual R ↥E → _) ∘ ((connEtalePairing B E C : ↥C → _) ∘
      (eC : _ → ↥C))) = (fun p ↦ (connMinusEtalePlusPairing B E C ePlus p.2,
        connPlusEtaleMinusPairing B E C ePlus p.1)) := by
    funext p
    refine Prod.ext (LinearMap.ext fun x ↦ ?_) (LinearMap.ext fun x ↦ ?_)
    · change B (p.1.1 + p.2.1) (x.1 + 0) = B p.2.1 x.1
      rw [add_zero, map_add, LinearMap.add_apply,
        range_ePlus_isTotallyIsotropicOn hSplit p.1.2.2 x.2.2, zero_add]
    · change B (p.1.1 + p.2.1) (0 + x.1) = B p.1.1 x.1
      rw [zero_add, map_add, LinearMap.add_apply,
        range_pelMinusIdempotent_isTotallyIsotropicOn hSplit p.2.2.2 x.2.2, add_zero]
  have hbij := eDualE.bijective.comp (hBijCE.comp eC.bijective)
  rw [hcomp] at hbij
  exact ((bijective_swapProdMap
    (connMinusEtalePlusPairing B E C ePlus) (connPlusEtaleMinusPairing B E C ePlus)).mp hbij).symm

/-- Bijectivity of `etaleMinusConnPlusPairing` and `etalePlusConnMinusPairing` from
`etaleConnPairing` under Rosati switching. -/
theorem crossPairing_bijective_of_etaleConn {B : LinearMap.BilinForm R D}
    {E C : Submodule R D} {ePlus : D →ₗ[R] D} (hSplit : IsSplitPelIdempotent B ePlus)
    (hE_inv : ∀ x ∈ E, ePlus x ∈ E) (hC_inv : ∀ x ∈ C, ePlus x ∈ C)
    (hBijEC : Function.Bijective (etaleConnPairing B E C)) :
    Function.Bijective (etaleMinusConnPlusPairing B E C ePlus) ∧
      Function.Bijective (etalePlusConnMinusPairing B E C ePlus) :=
  (crossPairing_bijective_of_connEtale (E := C) (C := E) hSplit hC_inv hE_inv hBijEC).symm

/-- Block-concatenation linear equivalence `((Fin a → R) × (Fin b → R)) ≃ₗ[R] (Fin (a + b) → R)`. -/
def finProdFinLinearEquiv (a b : ℕ) :
    ((Fin a → R) × (Fin b → R)) ≃ₗ[R] (Fin (a + b) → R) where
  toFun p := Fin.addCases p.1 p.2
  map_add' _ _ := funext (Fin.addCases
    (fun i ↦ by simp only [Fin.addCases_left, Prod.fst_add, Pi.add_apply])
    (fun j ↦ by simp only [Fin.addCases_right, Prod.snd_add, Pi.add_apply]))
  map_smul' _ _ := funext (Fin.addCases
    (fun i ↦ by simp only [Fin.addCases_left, Prod.smul_fst, Pi.smul_apply, RingHom.id_apply])
    (fun j ↦ by simp only [Fin.addCases_right, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]))
  invFun f := (fun i ↦ f (Fin.castAdd b i), fun j ↦ f (Fin.natAdd a j))
  left_inv _ := Prod.ext (funext fun i ↦ by simp only [Fin.addCases_left])
    (funext fun j ↦ by simp only [Fin.addCases_right])
  right_inv _ := funext (Fin.addCases (fun i ↦ by simp only [Fin.addCases_left])
    (fun j ↦ by simp only [Fin.addCases_right]))

section SignatureExchange

variable {B : LinearMap.BilinForm R D} {E C : Submodule R D} {ePlus : D →ₗ[R] D}

/-- Cross-idempotent isomorphism `C⁺ ≃ₗ[R] Dual(E⁻)` (`\label{thm:pel-pol-signature-exchange}`). -/
noncomputable def connPlusDualEtaleMinusEquiv (hEC : IsCompl E C) (hE : IsTotallyIsotropicOn B E)
    (hC : IsTotallyIsotropicOn B C) (hSplit : IsSplitPelIdempotent B ePlus)
    (hE_inv : ∀ x ∈ E, ePlus x ∈ E) (hC_inv : ∀ x ∈ C, ePlus x ∈ C)
    (hBij : Function.Bijective (B : D →ₗ[R] Module.Dual R D)) :
    ↥(connPlusSubmodule C ePlus) ≃ₗ[R] Module.Dual R ↥(etaleMinusSubmodule E ePlus) :=
  LinearEquiv.ofBijective (connPlusEtaleMinusPairing B E C ePlus)
    (crossPairing_bijective_of_connEtale hSplit hE_inv hC_inv
      ((bijective_bilinForm_iff_connEtale_and_etaleConn hEC hE hC).mp hBij).1).1

/-- Cross-idempotent isomorphism `C⁻ ≃ₗ[R] Dual(E⁺)` (`\label{thm:pel-pol-signature-exchange}`). -/
noncomputable def connMinusDualEtalePlusEquiv (hEC : IsCompl E C) (hE : IsTotallyIsotropicOn B E)
    (hC : IsTotallyIsotropicOn B C) (hSplit : IsSplitPelIdempotent B ePlus)
    (hE_inv : ∀ x ∈ E, ePlus x ∈ E) (hC_inv : ∀ x ∈ C, ePlus x ∈ C)
    (hBij : Function.Bijective (B : D →ₗ[R] Module.Dual R D)) :
    ↥(connMinusSubmodule C ePlus) ≃ₗ[R] Module.Dual R ↥(etalePlusSubmodule E ePlus) :=
  LinearEquiv.ofBijective (connMinusEtalePlusPairing B E C ePlus)
    (crossPairing_bijective_of_connEtale hSplit hE_inv hC_inv
      ((bijective_bilinForm_iff_connEtale_and_etaleConn hEC hE hC).mp hBij).1).2

/-- Cross-idempotent isomorphism `E⁻ ≃ₗ[R] Dual(C⁺)` (`\label{thm:pel-pol-signature-exchange}`). -/
noncomputable def etaleMinusDualConnPlusEquiv (hEC : IsCompl E C) (hE : IsTotallyIsotropicOn B E)
    (hC : IsTotallyIsotropicOn B C) (hSplit : IsSplitPelIdempotent B ePlus)
    (hE_inv : ∀ x ∈ E, ePlus x ∈ E) (hC_inv : ∀ x ∈ C, ePlus x ∈ C)
    (hBij : Function.Bijective (B : D →ₗ[R] Module.Dual R D)) :
    ↥(etaleMinusSubmodule E ePlus) ≃ₗ[R] Module.Dual R ↥(connPlusSubmodule C ePlus) :=
  LinearEquiv.ofBijective (etaleMinusConnPlusPairing B E C ePlus)
    (crossPairing_bijective_of_etaleConn hSplit hE_inv hC_inv
      ((bijective_bilinForm_iff_connEtale_and_etaleConn hEC hE hC).mp hBij).2).1

/-- Cross-idempotent isomorphism `E⁺ ≃ₗ[R] Dual(C⁻)` (`\label{thm:pel-pol-signature-exchange}`). -/
noncomputable def etalePlusDualConnMinusEquiv (hEC : IsCompl E C) (hE : IsTotallyIsotropicOn B E)
    (hC : IsTotallyIsotropicOn B C) (hSplit : IsSplitPelIdempotent B ePlus)
    (hE_inv : ∀ x ∈ E, ePlus x ∈ E) (hC_inv : ∀ x ∈ C, ePlus x ∈ C)
    (hBij : Function.Bijective (B : D →ₗ[R] Module.Dual R D)) :
    ↥(etalePlusSubmodule E ePlus) ≃ₗ[R] Module.Dual R ↥(connMinusSubmodule C ePlus) :=
  LinearEquiv.ofBijective (etalePlusConnMinusPairing B E C ePlus)
    (crossPairing_bijective_of_etaleConn hSplit hE_inv hC_inv
      ((bijective_bilinForm_iff_connEtale_and_etaleConn hEC hE hC).mp hBij).2).2

/-- **Signature `(a, b)` rank exchange for `E⁻`** (`\label{thm:pel-pol-signature-exchange}`). -/
noncomputable def etaleMinusFinEquiv {a : ℕ} (hEC : IsCompl E C) (hE : IsTotallyIsotropicOn B E)
    (hC : IsTotallyIsotropicOn B C) (hSplit : IsSplitPelIdempotent B ePlus)
    (hE_inv : ∀ x ∈ E, ePlus x ∈ E) (hC_inv : ∀ x ∈ C, ePlus x ∈ C)
    (hBij : Function.Bijective (B : D →ₗ[R] Module.Dual R D))
    (eCPlus : ↥(connPlusSubmodule C ePlus) ≃ₗ[R] (Fin a → R)) :
    ↥(etaleMinusSubmodule E ePlus) ≃ₗ[R] (Fin a → R) :=
  (etaleMinusDualConnPlusEquiv hEC hE hC hSplit hE_inv hC_inv hBij).trans
    ((dualTransposeLinearEquiv eCPlus).symm.trans (Module.piEquiv (Fin a) R R).symm)

/-- **Signature `(a, b)` rank exchange for `E⁺`** (`\label{thm:pel-pol-signature-exchange}`). -/
noncomputable def etalePlusFinEquiv {b : ℕ} (hEC : IsCompl E C) (hE : IsTotallyIsotropicOn B E)
    (hC : IsTotallyIsotropicOn B C) (hSplit : IsSplitPelIdempotent B ePlus)
    (hE_inv : ∀ x ∈ E, ePlus x ∈ E) (hC_inv : ∀ x ∈ C, ePlus x ∈ C)
    (hBij : Function.Bijective (B : D →ₗ[R] Module.Dual R D))
    (eCMinus : ↥(connMinusSubmodule C ePlus) ≃ₗ[R] (Fin b → R)) :
    ↥(etalePlusSubmodule E ePlus) ≃ₗ[R] (Fin b → R) :=
  (etalePlusDualConnMinusEquiv hEC hE hC hSplit hE_inv hC_inv hBij).trans
    ((dualTransposeLinearEquiv eCMinus).symm.trans (Module.piEquiv (Fin b) R R).symm)

/-- Coordinate trivialization `range ePlus ≃ₗ[R] (Fin (a + b) → R)`
(`\label{thm:pel-pol-signature-exchange}`). -/
noncomputable def rangePlusFinEquiv {a b : ℕ} (hEC : IsCompl E C)
    (hE : IsTotallyIsotropicOn B E) (hC : IsTotallyIsotropicOn B C)
    (hSplit : IsSplitPelIdempotent B ePlus) (hE_inv : ∀ x ∈ E, ePlus x ∈ E)
    (hC_inv : ∀ x ∈ C, ePlus x ∈ C) (hBij : Function.Bijective (B : D →ₗ[R] Module.Dual R D))
    (eCPlus : ↥(connPlusSubmodule C ePlus) ≃ₗ[R] (Fin a → R))
    (eCMinus : ↥(connMinusSubmodule C ePlus) ≃ₗ[R] (Fin b → R)) :
    ↥(LinearMap.range ePlus) ≃ₗ[R] (Fin (a + b) → R) :=
  (rangeIdempotentSplitEquiv hEC hSplit.1 hE_inv hC_inv).symm.trans
    (((LinearEquiv.prodComm R _ _).trans
      (eCPlus.prodCongr (etalePlusFinEquiv hEC hE hC hSplit hE_inv hC_inv hBij eCMinus))).trans
      (finProdFinLinearEquiv a b))

/-- Coordinate trivialization `range (pelMinusIdempotent ePlus) ≃ₗ[R] (Fin (a + b) → R)`
(`\label{thm:pel-pol-signature-exchange}`). -/
noncomputable def rangeMinusFinEquiv {a b : ℕ} (hEC : IsCompl E C)
    (hE : IsTotallyIsotropicOn B E) (hC : IsTotallyIsotropicOn B C)
    (hSplit : IsSplitPelIdempotent B ePlus) (hE_inv : ∀ x ∈ E, ePlus x ∈ E)
    (hC_inv : ∀ x ∈ C, ePlus x ∈ C) (hBij : Function.Bijective (B : D →ₗ[R] Module.Dual R D))
    (eCPlus : ↥(connPlusSubmodule C ePlus) ≃ₗ[R] (Fin a → R))
    (eCMinus : ↥(connMinusSubmodule C ePlus) ≃ₗ[R] (Fin b → R)) :
    ↥(LinearMap.range (pelMinusIdempotent ePlus)) ≃ₗ[R] (Fin (a + b) → R) :=
  (rangeIdempotentSplitEquiv hEC (pelMinusIdempotent_comp_self hSplit.1)
    (fun x hx ↦ E.sub_mem hx (hE_inv x hx)) (fun x hx ↦ C.sub_mem hx (hC_inv x hx))).symm.trans
      (((etaleMinusFinEquiv hEC hE hC hSplit hE_inv hC_inv hBij eCPlus).prodCongr eCMinus).trans
        (finProdFinLinearEquiv a b))

/-- **Kottwitz signature `(a, b)` rank balance theorem**
(`\label{thm:pel-pol-signature-exchange}`). -/
theorem finrank_pelIdempotent_balance [Nontrivial R] {a b : ℕ} (hEC : IsCompl E C)
    (hE : IsTotallyIsotropicOn B E) (hC : IsTotallyIsotropicOn B C)
    (hSplit : IsSplitPelIdempotent B ePlus) (hE_inv : ∀ x ∈ E, ePlus x ∈ E)
    (hC_inv : ∀ x ∈ C, ePlus x ∈ C) (hBij : Function.Bijective (B : D →ₗ[R] Module.Dual R D))
    (eCPlus : ↥(connPlusSubmodule C ePlus) ≃ₗ[R] (Fin a → R))
    (eCMinus : ↥(connMinusSubmodule C ePlus) ≃ₗ[R] (Fin b → R)) :
    Module.finrank R ↥(etalePlusSubmodule E ePlus) = b ∧
      Module.finrank R ↥(etaleMinusSubmodule E ePlus) = a ∧
      Module.finrank R ↥(LinearMap.range ePlus) = a + b ∧
      Module.finrank R ↥(LinearMap.range (pelMinusIdempotent ePlus)) = a + b := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(etalePlusFinEquiv hEC hE hC hSplit hE_inv hC_inv hBij eCMinus).finrank_eq,
      Module.finrank_pi, Fintype.card_fin]
  · rw [(etaleMinusFinEquiv hEC hE hC hSplit hE_inv hC_inv hBij eCPlus).finrank_eq,
      Module.finrank_pi, Fintype.card_fin]
  · rw [(rangePlusFinEquiv hEC hE hC hSplit hE_inv hC_inv hBij eCPlus eCMinus).finrank_eq,
      Module.finrank_pi, Fintype.card_fin]
  · rw [(rangeMinusFinEquiv hEC hE hC hSplit hE_inv hC_inv hBij eCPlus
      eCMinus).finrank_eq, Module.finrank_pi, Fintype.card_fin]

end SignatureExchange

end SplitPelIdempotents

/-! ### 4. Canonical Model and the Ordinary PEL Levi Group `GL_a(R) × GL_b(R)` -/

section CanonicalPelLevi

universe u

/-- Canonical ordinary PEL module `D_std(a, b, R) := ((Fin a → R) × (Fin b → R)) ×
((Fin b → R) × (Fin a → R))` (`\label{def:pel-pol-std-levi}`). -/
abbrev StdPelSpace (R : Type u) (a b : ℕ) : Type u :=
  ((Fin a → R) × (Fin b → R)) × ((Fin b → R) × (Fin a → R))

/-- Standard connected submodule `C_std = ((Fin a → R) × (Fin b → R)) × {0}`. -/
def stdPelConnSubmodule (R : Type*) [CommRing R] (a b : ℕ) : Submodule R (StdPelSpace R a b) :=
  LinearMap.range (LinearMap.inl R ((Fin a → R) × (Fin b → R)) ((Fin b → R) × (Fin a → R)))

/-- Standard étale submodule `E_std = {0} × ((Fin b → R) × (Fin a → R))`. -/
def stdPelEtaleSubmodule (R : Type*) [CommRing R] (a b : ℕ) : Submodule R (StdPelSpace R a b) :=
  LinearMap.range (LinearMap.inr R ((Fin a → R) × (Fin b → R)) ((Fin b → R) × (Fin a → R)))

/-- Membership characterization for `stdPelConnSubmodule`: `x ∈ C_std ↔ x.2 = 0`. -/
theorem mem_stdPelConnSubmodule_iff {R : Type*} [CommRing R] {a b : ℕ} (x : StdPelSpace R a b) :
    x ∈ stdPelConnSubmodule R a b ↔ x.2 = 0 :=
  ⟨fun ⟨_c, hc⟩ ↦ hc ▸ rfl, fun hx ↦ ⟨x.1, Prod.ext rfl hx.symm⟩⟩

/-- Membership characterization for `stdPelEtaleSubmodule`: `x ∈ E_std ↔ x.1 = 0`. -/
theorem mem_stdPelEtaleSubmodule_iff {R : Type*} [CommRing R] {a b : ℕ} (x : StdPelSpace R a b) :
    x ∈ stdPelEtaleSubmodule R a b ↔ x.1 = 0 :=
  ⟨fun ⟨_e, he⟩ ↦ he ▸ rfl, fun hx ↦ ⟨x.2, Prod.ext hx.symm rfl⟩⟩

/-- Direct-sum complementarity of `stdPelEtaleSubmodule` and `stdPelConnSubmodule`. -/
theorem isCompl_stdPelEtale_stdPelConn (R : Type*) [CommRing R] (a b : ℕ) :
    IsCompl (stdPelEtaleSubmodule R a b) (stdPelConnSubmodule R a b) := by
  refine IsCompl.of_eq ?_ ?_
  · ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot, mem_stdPelEtaleSubmodule_iff,
      mem_stdPelConnSubmodule_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2, fun hx ↦ ⟨congrArg Prod.fst hx, congrArg Prod.snd hx⟩⟩
  · ext x
    simp only [Submodule.mem_top, iff_true]
    exact (Prod.ext (zero_add x.1) (add_zero x.2) : ((0, x.2) : StdPelSpace R a b) + (x.1, 0) = x)
      ▸ Submodule.add_mem_sup ⟨x.2, rfl⟩ ⟨x.1, rfl⟩

/-- Canonical split-prime PEL idempotent `((c⁺, c⁻), (e⁺, e⁻)) ↦ ((c⁺, 0), (e⁺, 0))`
(`\label{def:pel-pol-std-levi}`). -/
def stdPelIdempotentPlus (R : Type*) [CommRing R] (a b : ℕ) :
    StdPelSpace R a b →ₗ[R] StdPelSpace R a b where
  toFun x := ((x.1.1, 0), (x.2.1, 0))
  map_add' _ _ := Prod.ext (Prod.ext rfl (add_zero 0).symm) (Prod.ext rfl (add_zero 0).symm)
  map_smul' r _ := Prod.ext (Prod.ext rfl (smul_zero r).symm) (Prod.ext rfl (smul_zero r).symm)

/-- Evaluation of `stdPelIdempotentPlus`. -/
@[scoped simp]
theorem stdPelIdempotentPlus_apply (R : Type*) [CommRing R] (a b : ℕ) (x : StdPelSpace R a b) :
    stdPelIdempotentPlus R a b x = ((x.1.1, 0), (x.2.1, 0)) := rfl

/-- Canonical scalar Frobenius `((c⁺, c⁻), (e⁺, e⁻)) ↦ ((ϖ • c⁺, ϖ • c⁻), (e⁺, e⁻))`
(`\label{def:pel-pol-std-levi}`). -/
def stdPelFrob (R : Type*) [CommRing R] (a b : ℕ) (ϖ : R) :
    StdPelSpace R a b →ₗ[R] StdPelSpace R a b where
  toFun x := ((ϖ • x.1.1, ϖ • x.1.2), x.2)
  map_add' _ _ := Prod.ext (Prod.ext (smul_add ϖ _ _) (smul_add ϖ _ _)) rfl
  map_smul' r _ := Prod.ext (Prod.ext (smul_comm ϖ r _) (smul_comm ϖ r _)) rfl

/-- Evaluation of `stdPelFrob`. -/
@[scoped simp]
theorem stdPelFrob_apply (R : Type*) [CommRing R] (a b : ℕ) (ϖ : R) (x : StdPelSpace R a b) :
    stdPelFrob R a b ϖ x = ((ϖ • x.1.1, ϖ • x.1.2), x.2) := rfl

/-- Canonical scalar Verschiebung `((c⁺, c⁻), (e⁺, e⁻)) ↦ ((c⁺, c⁻), (ϖ • e⁺, ϖ • e⁻))`
(`\label{def:pel-pol-std-levi}`). -/
def stdPelVerschiebung (R : Type*) [CommRing R] (a b : ℕ) (ϖ : R) :
    StdPelSpace R a b →ₗ[R] StdPelSpace R a b where
  toFun x := (x.1, (ϖ • x.2.1, ϖ • x.2.2))
  map_add' _ _ := Prod.ext rfl (Prod.ext (smul_add ϖ _ _) (smul_add ϖ _ _))
  map_smul' r _ := Prod.ext rfl (Prod.ext (smul_comm ϖ r _) (smul_comm ϖ r _))

/-- Evaluation of `stdPelVerschiebung`. -/
@[scoped simp]
theorem stdPelVerschiebung_apply (R : Type*) [CommRing R] (a b : ℕ) (ϖ : R)
    (x : StdPelSpace R a b) : stdPelVerschiebung R a b ϖ x = (x.1, (ϖ • x.2.1, ϖ • x.2.2)) := rfl

/-- Canonical PEL symplectic-unitary alternating block pairing on `StdPelSpace R a b`
(`\label{def:pel-pol-std-levi}`). -/
def stdPelBilinForm (R : Type*) [CommRing R] (a b : ℕ) :
    LinearMap.BilinForm R (StdPelSpace R a b) :=
  LinearMap.mk₂ R
    (fun x y ↦ (dotProduct x.1.1 y.2.2 + dotProduct x.1.2 y.2.1) -
      (dotProduct x.2.2 y.1.1 + dotProduct x.2.1 y.1.2))
    (fun x₁ x₂ y ↦ by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct]
      ring)
    (fun r x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]
      ring)
    (fun x y₁ y₂ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]
      ring)
    (fun r x y ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]
      ring)

/-- Evaluation of `stdPelBilinForm`. -/
@[scoped simp]
theorem stdPelBilinForm_apply (R : Type*) [CommRing R] (a b : ℕ) (x y : StdPelSpace R a b) :
    stdPelBilinForm R a b x y = (dotProduct x.1.1 y.2.2 + dotProduct x.1.2 y.2.1) -
      (dotProduct x.2.2 y.1.1 + dotProduct x.2.1 y.1.2) := rfl

/-- The canonical pairing `stdPelBilinForm R a b` is alternating. -/
theorem stdPelBilinForm_isAlt (R : Type*) [CommRing R] (a b : ℕ) :
    (stdPelBilinForm R a b).IsAlt := fun x ↦ by
  simp only [stdPelBilinForm_apply, dotProduct_comm x.2.2 x.1.1, dotProduct_comm x.2.1 x.1.2,
    sub_self]

/-- Unconditional Dieudonné compatibility of `(stdPelBilinForm, stdPelFrob, stdPelVerschiebung)`
(`\label{thm:pel-pol-levi-stabilizer}`). -/
theorem stdPelBilinForm_isDieudonnePolarization (R : Type*) [CommRing R] (a b : ℕ) (ϖ : R) :
    IsDieudonnePolarization (stdPelBilinForm R a b)
      (stdPelFrob R a b ϖ) (stdPelVerschiebung R a b ϖ) :=
  ⟨stdPelBilinForm_isAlt R a b, fun _ _ ↦ by
    simp only [stdPelBilinForm_apply, stdPelFrob_apply, stdPelVerschiebung_apply,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]⟩

/-- Unconditional split-prime PEL idempotent property of `stdPelIdempotentPlus R a b`
(`\label{thm:pel-pol-levi-stabilizer}`). -/
theorem stdPelIdempotentPlus_isSplitPelIdempotent (R : Type*) [CommRing R] (a b : ℕ) :
    IsSplitPelIdempotent (stdPelBilinForm R a b) (stdPelIdempotentPlus R a b) := by
  refine ⟨?_, fun x y ↦ by simp [stdPelBilinForm_apply, stdPelIdempotentPlus_apply,
    pelMinusIdempotent_apply]⟩
  ext
  all_goals rfl

/-- Unconditional total isotropy of `stdPelEtaleSubmodule R a b`. -/
theorem stdPelEtale_isTotallyIsotropicOn (R : Type*) [CommRing R] (a b : ℕ) :
    IsTotallyIsotropicOn (stdPelBilinForm R a b) (stdPelEtaleSubmodule R a b) :=
  fun _ ⟨_e₁, he₁⟩ _ ⟨_e₂, he₂⟩ ↦ by simp [ ← he₁, ← he₂, stdPelBilinForm_apply]

/-- Unconditional total isotropy of `stdPelConnSubmodule R a b`. -/
theorem stdPelConn_isTotallyIsotropicOn (R : Type*) [CommRing R] (a b : ℕ) :
    IsTotallyIsotropicOn (stdPelBilinForm R a b) (stdPelConnSubmodule R a b) :=
  fun _ ⟨_c₁, hc₁⟩ _ ⟨_c₂, hc₂⟩ ↦ by simp [← hc₁, ← hc₂, stdPelBilinForm_apply]

/-- **Unimodularity of `stdPelBilinForm`** (`\label{thm:pel-pol-levi-stabilizer}`). -/
theorem stdPelBilinForm_bijective (R : Type*) [CommRing R] (a b : ℕ) :
    Function.Bijective
      (stdPelBilinForm R a b : StdPelSpace R a b →ₗ[R] Module.Dual R (StdPelSpace R a b)) := by
  let ePerm : StdPelSpace R a b ≃ₗ[R] StdPelSpace R a b :=
    { toFun := fun x ↦ ((-x.2.2, -x.2.1), (x.1.2, x.1.1))
      map_add' := fun x y ↦ Prod.ext (Prod.ext (neg_add x.2.2 y.2.2) (neg_add x.2.1 y.2.1)) rfl
      map_smul' := fun r x ↦ Prod.ext (Prod.ext (smul_neg r x.2.2).symm (smul_neg r x.2.1).symm) rfl
      invFun := fun y ↦ ((y.2.2, y.2.1), (-y.1.2, -y.1.1))
      left_inv := fun x ↦ Prod.ext rfl (Prod.ext (neg_neg x.2.1) (neg_neg x.2.2))
      right_inv := fun y ↦ Prod.ext (Prod.ext (neg_neg y.1.1) (neg_neg y.1.2)) rfl }
  let eDual := ePerm.trans ((((Module.piEquiv (Fin a) R R).prodCongr
    (Module.piEquiv (Fin b) R R)).prodCongr ((Module.piEquiv (Fin b) R R).prodCongr
    (Module.piEquiv (Fin a) R R))).trans ((prodDualLinearEquiv.symm.prodCongr
    prodDualLinearEquiv.symm).trans prodDualLinearEquiv.symm))
  have hpi : ∀ {n : ℕ} (u v : Fin n → R), Module.piEquiv (Fin n) R R u v = dotProduct v u :=
    fun _ _ ↦ by simp only [Module.piEquiv_apply_apply, dotProduct, smul_eq_mul]
  have heq : (stdPelBilinForm R a b : StdPelSpace R a b → Module.Dual R (StdPelSpace R a b)) =
      eDual := funext fun x ↦ LinearMap.ext fun y ↦ by
    change stdPelBilinForm R a b x y =
      (Module.piEquiv (Fin a) R R (-x.2.2) y.1.1 + Module.piEquiv (Fin b) R R (-x.2.1) y.1.2) +
        (Module.piEquiv (Fin b) R R x.1.2 y.2.1 + Module.piEquiv (Fin a) R R x.1.1 y.2.2)
    simp only [stdPelBilinForm_apply, hpi, neg_dotProduct, dotProduct_comm y.1.1,
      dotProduct_comm y.1.2, dotProduct_comm y.2.1, dotProduct_comm y.2.2]
    ring
  exact heq ▸ eDual.bijective

/-- Block-diagonal ordinary PEL Levi matrix `diag(g⁺, g⁻, (g⁻⁻¹)ᵀ, (g⁺⁻¹)ᵀ)`
(`\label{def:pel-pol-std-levi}`). -/
def pelLeviMatrix {R : Type*} [CommRing R] {a b : ℕ}
    (gPlus : (Matrix (Fin a) (Fin a) R)ˣ) (gMinus : (Matrix (Fin b) (Fin b) R)ˣ) :
    Matrix ((Fin a ⊕ Fin b) ⊕ (Fin b ⊕ Fin a)) ((Fin a ⊕ Fin b) ⊕ (Fin b ⊕ Fin a)) R :=
  Matrix.fromBlocks
    (Matrix.fromBlocks (gPlus : Matrix (Fin a) (Fin a) R) 0 0 (gMinus : Matrix (Fin b) (Fin b) R))
    0 0 (Matrix.fromBlocks (Matrix.transpose (↑(gMinus⁻¹) : Matrix (Fin b) (Fin b) R)) 0 0
      (Matrix.transpose (↑(gPlus⁻¹) : Matrix (Fin a) (Fin a) R)))

/-- `pelLeviMatrix` sends `(1, 1)` to `1`. -/
@[scoped simp]
theorem pelLeviMatrix_one (R : Type*) [CommRing R] (a b : ℕ) :
    pelLeviMatrix (1 : (Matrix (Fin a) (Fin a) R)ˣ) (1 : (Matrix (Fin b) (Fin b) R)ˣ) = 1 := by
  simp [pelLeviMatrix, Matrix.fromBlocks_one]

/-- Multiplicativity of `pelLeviMatrix` on `GL_a(R) × GL_b(R)`. -/
theorem pelLeviMatrix_mul {R : Type*} [CommRing R] {a b : ℕ}
    (gPlus hPlus : (Matrix (Fin a) (Fin a) R)ˣ) (gMinus hMinus : (Matrix (Fin b) (Fin b) R)ˣ) :
    pelLeviMatrix (gPlus * hPlus) (gMinus * hMinus) =
      pelLeviMatrix gPlus gMinus * pelLeviMatrix hPlus hMinus := by
  simp [pelLeviMatrix, Matrix.fromBlocks_multiply, mul_inv_rev, Matrix.transpose_mul]

/-- Contragredient ordinary PEL Levi `R`-linear equivalence on `StdPelSpace R a b`
(`\label{def:pel-pol-std-levi}`). -/
def pelLeviLinearEquiv {R : Type*} [CommRing R] {a b : ℕ}
    (gPlus : (Matrix (Fin a) (Fin a) R)ˣ) (gMinus : (Matrix (Fin b) (Fin b) R)ˣ) :
    StdPelSpace R a b ≃ₗ[R] StdPelSpace R a b where
  toFun x := (((gPlus : Matrix (Fin a) (Fin a) R) *ᵥ x.1.1,
      (gMinus : Matrix (Fin b) (Fin b) R) *ᵥ x.1.2),
    (Matrix.transpose (↑(gMinus⁻¹) : Matrix (Fin b) (Fin b) R) *ᵥ x.2.1,
      Matrix.transpose (↑(gPlus⁻¹) : Matrix (Fin a) (Fin a) R) *ᵥ x.2.2))
  map_add' _ _ := by simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, Prod.mk_add_mk]
  map_smul' _ _ := by
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, RingHom.id_apply, Prod.smul_mk]
  invFun x := (((↑(gPlus⁻¹) : Matrix (Fin a) (Fin a) R) *ᵥ x.1.1,
      (↑(gMinus⁻¹) : Matrix (Fin b) (Fin b) R) *ᵥ x.1.2),
    (Matrix.transpose (gMinus : Matrix (Fin b) (Fin b) R) *ᵥ x.2.1,
      Matrix.transpose (gPlus : Matrix (Fin a) (Fin a) R) *ᵥ x.2.2))
  left_inv _ := by simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec,
    ← Matrix.transpose_mul, Matrix.transpose_one]
  right_inv _ := by simp only [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec,
    ← Matrix.transpose_mul, Matrix.transpose_one]

/-- Evaluation of `pelLeviLinearEquiv`. -/
@[scoped simp]
theorem pelLeviLinearEquiv_apply {R : Type*} [CommRing R] {a b : ℕ}
    (gPlus : (Matrix (Fin a) (Fin a) R)ˣ) (gMinus : (Matrix (Fin b) (Fin b) R)ˣ)
    (x : StdPelSpace R a b) : pelLeviLinearEquiv gPlus gMinus x =
      (((gPlus : Matrix (Fin a) (Fin a) R) *ᵥ x.1.1, (gMinus : Matrix (Fin b) (Fin b) R) *ᵥ x.1.2),
       (Matrix.transpose (↑(gMinus⁻¹) : Matrix (Fin b) (Fin b) R) *ᵥ x.2.1,
        Matrix.transpose (↑(gPlus⁻¹) : Matrix (Fin a) (Fin a) R) *ᵥ x.2.2)) := rfl

private lemma dotProduct_mulVec_invTranspose {R : Type*} [CommRing R] {n : ℕ}
    (g : (Matrix (Fin n) (Fin n) R)ˣ) (u v : Fin n → R) :
    dotProduct ((g : Matrix (Fin n) (Fin n) R) *ᵥ u)
      (Matrix.transpose (↑(g⁻¹) : Matrix (Fin n) (Fin n) R) *ᵥ v) = dotProduct u v := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    ← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one, Matrix.one_mulVec]

/-- Contragredient ordinary PEL Levi automorphism bundled as a bilinear `IsometryEquiv` of
`stdPelBilinForm R a b` (`\label{def:pel-pol-std-levi}`). -/
def pelLeviIsometryEquiv {R : Type*} [CommRing R] {a b : ℕ}
    (gPlus : (Matrix (Fin a) (Fin a) R)ˣ) (gMinus : (Matrix (Fin b) (Fin b) R)ˣ) :
    (stdPelBilinForm R a b).IsometryEquiv (stdPelBilinForm R a b) where
  toLinearEquiv := pelLeviLinearEquiv gPlus gMinus
  map_app' x y := by
    change stdPelBilinForm R a b (pelLeviLinearEquiv gPlus gMinus x)
      (pelLeviLinearEquiv gPlus gMinus y) = stdPelBilinForm R a b x y
    simp only [stdPelBilinForm_apply, pelLeviLinearEquiv_apply, dotProduct_mulVec_invTranspose]
    have h1 : dotProduct (Matrix.transpose (↑(gPlus⁻¹) : Matrix (Fin a) (Fin a) R) *ᵥ x.2.2)
        ((gPlus : Matrix (Fin a) (Fin a) R) *ᵥ y.1.1) = dotProduct x.2.2 y.1.1 := by
      rw [dotProduct_comm, dotProduct_mulVec_invTranspose, dotProduct_comm]
    have h2 : dotProduct (Matrix.transpose (↑(gMinus⁻¹) : Matrix (Fin b) (Fin b) R) *ᵥ x.2.1)
        ((gMinus : Matrix (Fin b) (Fin b) R) *ᵥ y.1.2) = dotProduct x.2.1 y.1.2 := by
      rw [dotProduct_comm, dotProduct_mulVec_invTranspose, dotProduct_comm]
    rw [h1, h2]

/-- Evaluation of `pelLeviIsometryEquiv`. -/
@[scoped simp]
theorem pelLeviIsometryEquiv_apply {R : Type*} [CommRing R] {a b : ℕ}
    (gPlus : (Matrix (Fin a) (Fin a) R)ˣ) (gMinus : (Matrix (Fin b) (Fin b) R)ˣ)
    (x : StdPelSpace R a b) :
    pelLeviIsometryEquiv gPlus gMinus x = pelLeviLinearEquiv gPlus gMinus x := rfl

/-- Every `pelLeviIsometryEquiv gPlus gMinus` commutes with `stdPelIdempotentPlus R a b`
(`\label{thm:pel-pol-levi-stabilizer}`). -/
theorem pelLeviIsometryEquiv_commutes_idempotent {R : Type*} [CommRing R] {a b : ℕ}
    (gPlus : (Matrix (Fin a) (Fin a) R)ˣ) (gMinus : (Matrix (Fin b) (Fin b) R)ˣ)
    (x : StdPelSpace R a b) :
    pelLeviIsometryEquiv gPlus gMinus (stdPelIdempotentPlus R a b x) =
      stdPelIdempotentPlus R a b (pelLeviIsometryEquiv gPlus gMinus x) := by
  simp [pelLeviIsometryEquiv_apply, pelLeviLinearEquiv_apply, stdPelIdempotentPlus_apply]

private lemma pelLevi_maps_submodules {R : Type*} [CommRing R] {a b : ℕ}
    (gPlus : (Matrix (Fin a) (Fin a) R)ˣ) (gMinus : (Matrix (Fin b) (Fin b) R)ˣ)
    (x : StdPelSpace R a b) :
    (x ∈ stdPelConnSubmodule R a b →
      pelLeviIsometryEquiv gPlus gMinus x ∈ stdPelConnSubmodule R a b) ∧
    (x ∈ stdPelEtaleSubmodule R a b →
      pelLeviIsometryEquiv gPlus gMinus x ∈ stdPelEtaleSubmodule R a b) := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [mem_stdPelConnSubmodule_iff] at hx ⊢
    change (Matrix.transpose (↑(gMinus⁻¹) : Matrix (Fin b) (Fin b) R) *ᵥ x.2.1,
      Matrix.transpose (↑(gPlus⁻¹) : Matrix (Fin a) (Fin a) R) *ᵥ x.2.2) = 0
    rw [congrArg Prod.fst hx, congrArg Prod.snd hx]
    simp
  · rw [mem_stdPelEtaleSubmodule_iff] at hx ⊢
    change ((gPlus : Matrix (Fin a) (Fin a) R) *ᵥ x.1.1,
      (gMinus : Matrix (Fin b) (Fin b) R) *ᵥ x.1.2) = 0
    rw [congrArg Prod.fst hx, congrArg Prod.snd hx]
    simp

/-- Every `pelLeviIsometryEquiv gPlus gMinus` stabilizes both `stdPelConnSubmodule` and
`stdPelEtaleSubmodule` (`\label{thm:pel-pol-levi-stabilizer}`). -/
theorem pelLeviIsometryEquiv_stabilizes_submodules {R : Type*} [CommRing R] {a b : ℕ}
    (gPlus : (Matrix (Fin a) (Fin a) R)ˣ) (gMinus : (Matrix (Fin b) (Fin b) R)ˣ)
    (x : StdPelSpace R a b) :
    (x ∈ stdPelConnSubmodule R a b ↔
      pelLeviIsometryEquiv gPlus gMinus x ∈ stdPelConnSubmodule R a b) ∧
    (x ∈ stdPelEtaleSubmodule R a b ↔
      pelLeviIsometryEquiv gPlus gMinus x ∈ stdPelEtaleSubmodule R a b) := by
  have hcancel : pelLeviIsometryEquiv gPlus⁻¹ gMinus⁻¹ (pelLeviIsometryEquiv gPlus gMinus x) = x :=
    (pelLeviLinearEquiv gPlus gMinus).symm_apply_apply x
  refine ⟨⟨(pelLevi_maps_submodules gPlus gMinus x).1, fun hx ↦ hcancel ▸
      (pelLevi_maps_submodules gPlus⁻¹ gMinus⁻¹ _).1 hx⟩,
    ⟨(pelLevi_maps_submodules gPlus gMinus x).2, fun hx ↦ hcancel ▸
      (pelLevi_maps_submodules gPlus⁻¹ gMinus⁻¹ _).2 hx⟩⟩

/-- Injectivity of `(g⁺, g⁻) ↦ pelLeviIsometryEquiv g⁺ g⁻`
(`\label{thm:pel-pol-levi-stabilizer}`). -/
theorem pelLeviIsometryEquiv_injective (R : Type*) [CommRing R] (a b : ℕ) :
    Function.Injective
      (fun g : (Matrix (Fin a) (Fin a) R)ˣ × (Matrix (Fin b) (Fin b) R)ˣ ↦
        pelLeviIsometryEquiv g.1 g.2) := by
  rintro ⟨g₁, g₂⟩ ⟨h₁, h₂⟩ heq
  refine Prod.ext (Units.ext ( Matrix.ext fun i j ↦ ?_)) (Units.ext (Matrix.ext fun i j ↦ ?_))
  · simpa [pelLeviIsometryEquiv_apply, pelLeviLinearEquiv_apply, Matrix.mulVec_single_one] using
      congrFun (congrArg (fun z : StdPelSpace R a b ↦ z.1.1)
        (DFunLike.congr_fun heq ((Pi.single j 1, 0), (0, 0)))) i
  · simpa [pelLeviIsometryEquiv_apply, pelLeviLinearEquiv_apply, Matrix.mulVec_single_one] using
      congrFun (congrArg (fun z : StdPelSpace R a b ↦ z.1.2)
        (DFunLike.congr_fun heq ((0, Pi.single j 1), (0, 0)))) i

private def matrixUnitsOfLinearEquiv {R : Type*} [CommRing R] {n : ℕ}
    (φ : (Fin n → R) ≃ₗ[R] (Fin n → R)) : (Matrix (Fin n) (Fin n) R)ˣ where
  val := LinearMap.toMatrix' φ.toLinearMap
  inv := LinearMap.toMatrix' φ.symm.toLinearMap
  val_inv := by rw [← LinearMap.toMatrix'_comp, φ.comp_symm, LinearMap.toMatrix'_id]
  inv_val := by rw [← LinearMap.toMatrix'_comp, φ.symm_comp, LinearMap.toMatrix'_id]

/-- **Exact ordinary PEL Levi stabilizer theorem**: every `B_std`-isometry equivalence `Φ` that
commutes with `stdPelIdempotentPlus` and whose forward and inverse maps preserve `C_std` and
`E_std` equals `pelLeviIsometryEquiv g⁺ g⁻` for a unique pair `(g⁺, g⁻) ∈ GL_a(R) × GL_b(R)`
(`\label{thm:pel-pol-levi-stabilizer}`). -/
theorem exists_unique_pelLevi_of_stabilizer {R : Type*} [CommRing R] {a b : ℕ}
    (Φ : (stdPelBilinForm R a b).IsometryEquiv (stdPelBilinForm R a b))
    (hIdem : ∀ x, Φ (stdPelIdempotentPlus R a b x) = stdPelIdempotentPlus R a b (Φ x))
    (hC : ∀ x ∈ stdPelConnSubmodule R a b, Φ x ∈ stdPelConnSubmodule R a b)
    (hCsym : ∀ x ∈ stdPelConnSubmodule R a b, Φ.symm x ∈ stdPelConnSubmodule R a b)
    (hE : ∀ x ∈ stdPelEtaleSubmodule R a b, Φ x ∈ stdPelEtaleSubmodule R a b) :
    ∃! g : (Matrix (Fin a) (Fin a) R)ˣ × (Matrix (Fin b) (Fin b) R)ˣ,
      Φ = pelLeviIsometryEquiv g.1 g.2 := by
  have hΦ_symm : ∀ z : StdPelSpace R a b, Φ (Φ.symm z) = z := Φ.toLinearEquiv.apply_symm_apply
  have hsymm_Φ : ∀ z : StdPelSpace R a b, Φ.symm (Φ z) = z := Φ.toLinearEquiv.symm_apply_apply
  have hIdemSym : ∀ y, Φ.symm (stdPelIdempotentPlus R a b y) =
      stdPelIdempotentPlus R a b (Φ.symm y) := fun y ↦
    Φ.toLinearEquiv.injective ((hΦ_symm _).trans ((hIdem _).trans (congrArg _ (hΦ_symm y))).symm)
  have hPlusConn : ∀ c : Fin a → R,
      Φ ((c, 0), (0, 0)) = (((Φ ((c, 0), (0, 0))).1.1, 0), (0, 0)) := fun c ↦
    Prod.ext (Prod.ext rfl (congrArg (fun z ↦ z.1.2) (hIdem ((c, 0), (0, 0)))))
      ((mem_stdPelConnSubmodule_iff _).mp (hC _ ⟨(c, 0), rfl⟩))
  have hMinusConn : ∀ c : Fin b → R,
      Φ ((0, c), (0, 0)) = ((0, (Φ ((0, c), (0, 0))).1.2), (0, 0)) := fun c ↦
    Prod.ext (Prod.ext (congrArg (fun z ↦ z.1.1)
      ((hIdem ((0, c), (0, 0))).symm.trans (map_zero Φ.toLinearMap))) rfl)
      ((mem_stdPelConnSubmodule_iff _).mp (hC _ ⟨(0, c), rfl⟩))
  let πC := LinearMap.fst R ((Fin a → R) × (Fin b → R)) ((Fin b → R) × (Fin a → R))
  let ιC := LinearMap.inl R ((Fin a → R) × (Fin b → R)) ((Fin b → R) × (Fin a → R))
  let π₁ := (LinearMap.fst R (Fin a → R) (Fin b → R)).comp πC
  let ι₁ := ιC.comp (LinearMap.inl R (Fin a → R) (Fin b → R))
  let π₂ := (LinearMap.snd R (Fin a → R) (Fin b → R)).comp πC
  let ι₂ := ιC.comp (LinearMap.inr R (Fin a → R) (Fin b → R))
  let φPlus : (Fin a → R) ≃ₗ[R] (Fin a → R) :=
    LinearEquiv.ofLinearMap (π₁.comp (Φ.toLinearEquiv.toLinearMap.comp ι₁))
      (π₁.comp (Φ.symm.toLinearEquiv.toLinearMap.comp ι₁))
      (LinearMap.ext fun c ↦ by
        have hsym : Φ.symm ((c, 0), (0, 0)) = (((Φ.symm ((c, 0), (0, 0))).1.1, 0), (0, 0)) :=
          Prod.ext (Prod.ext rfl (congrArg (fun z ↦ z.1.2) (hIdemSym ((c, 0), (0, 0)))))
            ((mem_stdPelConnSubmodule_iff _).mp (hCsym _ ⟨(c, 0), rfl⟩))
        exact congrArg (fun z ↦ z.1.1) ((congrArg Φ hsym).symm.trans (hΦ_symm _)))
      (LinearMap.ext fun c ↦ congrArg (fun z ↦ z.1.1)
        ((congrArg Φ.symm (hPlusConn c)).symm.trans (hsymm_Φ _)))
  let φMinus : (Fin b → R) ≃ₗ[R] (Fin b → R) :=
    LinearEquiv.ofLinearMap (π₂.comp (Φ.toLinearEquiv.toLinearMap.comp ι₂))
      (π₂.comp (Φ.symm.toLinearEquiv.toLinearMap.comp ι₂))
      (LinearMap.ext fun c ↦ by
        have hsym : Φ.symm ((0, c), (0, 0)) = ((0, (Φ.symm ((0, c), (0, 0))).1.2), (0, 0)) :=
          Prod.ext (Prod.ext (congrArg (fun z ↦ z.1.1)
            ((hIdemSym ((0, c), (0, 0))).symm.trans (map_zero Φ.symm.toLinearEquiv))) rfl)
            ((mem_stdPelConnSubmodule_iff _).mp (hCsym _ ⟨(0, c), rfl⟩))
        exact congrArg (fun z ↦ z.1.2) ((congrArg Φ hsym).symm.trans (hΦ_symm _)))
      (LinearMap.ext fun c ↦ congrArg (fun z ↦ z.1.2)
        ((congrArg Φ.symm (hMinusConn c)).symm.trans (hsymm_Φ _)))
  let gPlus := matrixUnitsOfLinearEquiv φPlus
  let gMinus := matrixUnitsOfLinearEquiv φMinus
  have hMain : Φ = pelLeviIsometryEquiv gPlus gMinus := by
    have hEqConn : ∀ c : (Fin a → R) × (Fin b → R),
        Φ (c, (0, 0)) = pelLeviIsometryEquiv gPlus gMinus (c, (0, 0)) := by
      rintro ⟨c₁, c₂⟩
      have hsplit : ((c₁, c₂), ((0 : Fin b → R), (0 : Fin a → R))) =
          ((c₁, 0), (0, 0)) + ((0, c₂), (0, 0)) :=
        Prod.ext (Prod.ext (add_zero c₁).symm (zero_add c₂).symm)
          (Prod.ext (add_zero 0).symm (add_zero 0).symm)
      rw [hsplit, map_add, map_add, hPlusConn c₁, hMinusConn c₂]
      have hm1 : (gPlus : Matrix (Fin a) (Fin a) R) *ᵥ c₁ = φPlus c₁ :=
        LinearMap.toMatrix'_mulVec φPlus.toLinearMap c₁
      have hm2 : (gMinus : Matrix (Fin b) (Fin b) R) *ᵥ c₂ = φMinus c₂ :=
        LinearMap.toMatrix'_mulVec φMinus.toLinearMap c₂
      simp [pelLeviIsometryEquiv_apply, pelLeviLinearEquiv_apply, hm1, hm2, φPlus, φMinus, π₁,
        π₂, ι₁, ι₂, πC, ιC, Prod.mk_zero_zero]
    let Ψ := Φ.trans (pelLeviIsometryEquiv gPlus gMinus).symm
    have hΨ_conn : ∀ c : (Fin a → R) × (Fin b → R), Ψ (c, (0, 0)) = (c, (0, 0)) := fun c ↦ by
      change (pelLeviIsometryEquiv gPlus gMinus).symm (Φ (c, (0, 0))) = (c, (0, 0))
      rw [hEqConn c]
      exact (pelLeviIsometryEquiv gPlus gMinus).toLinearEquiv.symm_apply_apply (c, (0, 0))
    have hΨ_etale : ∀ e : (Fin b → R) × (Fin a → R), Ψ ((0, 0), e) = ((0, 0), e) := fun e ↦ by
      have he1 : (Ψ ((0, 0), e)).1 = 0 := (mem_stdPelEtaleSubmodule_iff _).mp
        ((pelLevi_maps_submodules gPlus⁻¹ gMinus⁻¹ (Φ ((0, 0), e))).2 (hE _ ⟨e, rfl⟩))
      refine Prod.ext he1 (Prod.ext (funext fun j ↦ ?_) (funext fun i ↦ ?_))
      · have hb := Ψ.map_app ((0, Pi.single j 1), (0, 0)) ((0, 0), e)
        rw [hΨ_conn (0, Pi.single j 1)] at hb
        simpa [stdPelBilinForm_apply] using hb
      · have hb := Ψ.map_app ((Pi.single i 1, 0), (0, 0)) ((0, 0), e)
        rw [hΨ_conn (Pi.single i 1, 0)] at hb
        simpa [stdPelBilinForm_apply] using hb
    refine DFunLike.ext _ _ fun x ↦ ?_
    have hx : x = (x.1, (0, 0)) + ((0, 0), x.2) := Prod.ext (add_zero x.1).symm (zero_add x.2).symm
    have hΨx : Ψ x = x := by rw [hx, map_add, hΨ_conn x.1, hΨ_etale x.2, ← hx]
    exact ((pelLeviIsometryEquiv gPlus gMinus).toLinearEquiv.apply_symm_apply (Φ x)).symm.trans
      (congrArg (pelLeviIsometryEquiv gPlus gMinus) hΨx)
  exact ⟨(gPlus, gMinus), hMain,
    fun ⟨_hPlus, _hMinus⟩ hEq ↦ pelLeviIsometryEquiv_injective R a b (hEq.symm.trans hMain)⟩

end CanonicalPelLevi

/-! ### 5. Signature `(2, 1)` Arithmetic Witnesses and Non-Switched Involution Sharpness -/

section ArithmeticWitnessesAndSharpness

/-- Unconditional signature `(2, 1)` Dieudonné polarization and genuine level-`2` torsion witness
over `ZMod 9` at `ϖ = 3` (`\label{prop:pel-pol-witnesses}`). -/
theorem zmodNinePelWitness_dieudonne_and_isotropy :
    IsDieudonnePolarization (stdPelBilinForm (ZMod 9) 2 1)
      (stdPelFrob (ZMod 9) 2 1 3) (stdPelVerschiebung (ZMod 9) 2 1 3) ∧
    IsSplitPelIdempotent (stdPelBilinForm (ZMod 9) 2 1) (stdPelIdempotentPlus (ZMod 9) 2 1) ∧
    (∃ e ∈ stdPelEtaleSubmodule (ZMod 9) 2 1, stdPelVerschiebung (ZMod 9) 2 1 3 e ≠ 0) ∧
    (∀ e ∈ stdPelEtaleSubmodule (ZMod 9) 2 1, (stdPelVerschiebung (ZMod 9) 2 1 3 ^ 2) e = 0) ∧
    IsTotallyIsotropicOn (stdPelBilinForm (ZMod 9) 2 1) (stdPelEtaleSubmodule (ZMod 9) 2 1) ∧
    IsTotallyIsotropicOn (stdPelBilinForm (ZMod 9) 2 1) (stdPelConnSubmodule (ZMod 9) 2 1) := by
  refine ⟨stdPelBilinForm_isDieudonnePolarization (ZMod 9) 2 1 3,
    stdPelIdempotentPlus_isSplitPelIdempotent (ZMod 9) 2 1, ?_, ?_,
    stdPelEtale_isTotallyIsotropicOn (ZMod 9) 2 1,
    stdPelConn_isTotallyIsotropicOn (ZMod 9) 2 1⟩
  · refine ⟨((0, 0), (fun _ ↦ 1, 0)), ⟨(fun _ ↦ 1, 0), rfl⟩, fun hzero ↦ ?_⟩
    have hval : (3 : ZMod 9) = 0 := by
      simpa [stdPelVerschiebung_apply] using
        congrFun (congrArg (fun z : StdPelSpace (ZMod 9) 2 1 ↦ z.2.1) hzero) 0
    exact absurd hval (by decide)
  · rintro _ ⟨e, rfl⟩
    have h9 : (3 : ZMod 9) * 3 = 0 := by decide
    change stdPelVerschiebung (ZMod 9) 2 1 3 (stdPelVerschiebung (ZMod 9) 2 1 3 ((0, 0), e)) = 0
    simp [stdPelVerschiebung_apply, smul_smul, h9]

private def stdPelConnPlusEquiv (R : Type*) [CommRing R] (a b : ℕ) :
    ↥(connPlusSubmodule (stdPelConnSubmodule R a b) (stdPelIdempotentPlus R a b)) ≃ₗ[R]
      (Fin a → R) where
  toFun c := c.1.1.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨((v, 0), (0, 0)), ⟨⟨(v, 0), rfl⟩, ⟨((v, 0), (0, 0)), rfl⟩⟩⟩
  left_inv c := by
    rcases c with ⟨⟨⟨c₁, c₂⟩, ⟨e₁, e₂⟩⟩, ⟨hc, hp⟩⟩
    have he : (e₁, e₂) = (0, 0) := (mem_stdPelConnSubmodule_iff _).mp hc
    have hp' : stdPelIdempotentPlus R a b ((c₁, c₂), (e₁, e₂)) = ((c₁, c₂), (e₁, e₂)) :=
      (mem_range_idempotent_iff (stdPelIdempotentPlus_isSplitPelIdempotent R a b).1 _).mp hp
    have hc2 : (0 : Fin b → R) = c₂ := congrArg (fun z : StdPelSpace R a b ↦ z.1.2) hp'
    exact Subtype.ext (Prod.ext (Prod.ext rfl hc2) he.symm)
  right_inv _ := rfl

private def stdPelConnMinusEquiv (R : Type*) [CommRing R] (a b : ℕ) :
    ↥(connMinusSubmodule (stdPelConnSubmodule R a b) (stdPelIdempotentPlus R a b)) ≃ₗ[R]
      (Fin b → R) where
  toFun c := c.1.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨((0, v), (0, 0)), ⟨⟨(0, v), rfl⟩, ⟨((0, v), (0, 0)),
    Prod.ext (Prod.ext (sub_zero 0) (sub_zero v)) (Prod.ext (sub_zero 0) (sub_zero 0))⟩⟩⟩
  left_inv c := by
    rcases c with ⟨⟨⟨c₁, c₂⟩, ⟨e₁, e₂⟩⟩, ⟨hc, hm⟩⟩
    have he : (e₁, e₂) = (0, 0) := (mem_stdPelConnSubmodule_iff _).mp hc
    have hm' : stdPelIdempotentPlus R a b ((c₁, c₂), (e₁, e₂)) = 0 :=
      (mem_range_pelMinusIdempotent_iff (stdPelIdempotentPlus_isSplitPelIdempotent R a b).1 _).mp hm
    have hc1 : (0 : Fin a → R) = c₁ := (congrArg (fun z : StdPelSpace R a b ↦ z.1.1) hm').symm
    exact Subtype.ext (Prod.ext (Prod.ext hc1 rfl) he.symm)
  right_inv _ := rfl

private lemma stdPel_submodules_inv (R : Type*) [CommRing R] (a b : ℕ) :
    (∀ x ∈ stdPelEtaleSubmodule R a b, stdPelIdempotentPlus R a b x ∈ stdPelEtaleSubmodule R a b) ∧
    (∀ x ∈ stdPelConnSubmodule R a b, stdPelIdempotentPlus R a b x ∈ stdPelConnSubmodule R a b) :=
  ⟨fun _ ⟨e, he⟩ ↦ he ▸ ⟨(e.1, 0), rfl⟩, fun _ ⟨c, hc⟩ ↦ hc ▸ ⟨(c.1, 0), rfl⟩⟩

/-- Unconditional signature `(2, 1) ↔ (1, 2)` coordinate exchange over `ZMod 9`
(`\label{prop:pel-pol-witnesses}`). -/
theorem zmodNinePelWitness_rank_exchange :
    Nonempty (↥(etalePlusSubmodule (stdPelEtaleSubmodule (ZMod 9) 2 1)
      (stdPelIdempotentPlus (ZMod 9) 2 1)) ≃ₗ[ZMod 9] (Fin 1 → ZMod 9)) ∧
    Nonempty (↥(etaleMinusSubmodule (stdPelEtaleSubmodule (ZMod 9) 2 1)
      (stdPelIdempotentPlus (ZMod 9) 2 1)) ≃ₗ[ZMod 9] (Fin 2 → ZMod 9)) ∧
    Nonempty (↥(LinearMap.range (stdPelIdempotentPlus (ZMod 9) 2 1)) ≃ₗ[ZMod 9]
      (Fin 3 → ZMod 9)) := by
  obtain ⟨hE, hC⟩ := stdPel_submodules_inv (ZMod 9) 2 1
  have hCompl := isCompl_stdPelEtale_stdPelConn (ZMod 9) 2 1
  have hIsoE := stdPelEtale_isTotallyIsotropicOn (ZMod 9) 2 1
  have hIsoC := stdPelConn_isTotallyIsotropicOn (ZMod 9) 2 1
  have hSplit := stdPelIdempotentPlus_isSplitPelIdempotent (ZMod 9) 2 1
  have hBij := stdPelBilinForm_bijective (ZMod 9) 2 1
  exact ⟨⟨etalePlusFinEquiv hCompl hIsoE hIsoC hSplit hE hC hBij
      (stdPelConnMinusEquiv (ZMod 9) 2 1)⟩,
    ⟨etaleMinusFinEquiv hCompl hIsoE hIsoC hSplit hE hC hBij
      (stdPelConnPlusEquiv (ZMod 9) 2 1)⟩,
    ⟨rangePlusFinEquiv hCompl hIsoE hIsoC hSplit hE hC hBij
      (stdPelConnPlusEquiv (ZMod 9) 2 1) (stdPelConnMinusEquiv (ZMod 9) 2 1)⟩⟩

/-- Unconditional integral witness over `ℤ` for signature `(2, 1)` unimodular PEL duality and
eigenspace rank balance `finrank = 3` (`\label{prop:pel-pol-witnesses}`). -/
theorem intPelWitness_unimodular_and_rank_exchange :
    Function.Bijective
      (stdPelBilinForm ℤ 2 1 : StdPelSpace ℤ 2 1 →ₗ[ℤ] Module.Dual ℤ (StdPelSpace ℤ 2 1)) ∧
    Module.finrank ℤ ↥(etalePlusSubmodule (stdPelEtaleSubmodule ℤ 2 1)
      (stdPelIdempotentPlus ℤ 2 1)) = 1 ∧
    Module.finrank ℤ ↥(etaleMinusSubmodule (stdPelEtaleSubmodule ℤ 2 1)
      (stdPelIdempotentPlus ℤ 2 1)) = 2 ∧
    Module.finrank ℤ ↥(LinearMap.range (stdPelIdempotentPlus ℤ 2 1)) = 3 ∧
    Module.finrank ℤ ↥(LinearMap.range (pelMinusIdempotent (stdPelIdempotentPlus ℤ 2 1))) = 3 := by
  obtain ⟨hE, hC⟩ := stdPel_submodules_inv ℤ 2 1
  have hbal := finrank_pelIdempotent_balance (isCompl_stdPelEtale_stdPelConn ℤ 2 1)
    (stdPelEtale_isTotallyIsotropicOn ℤ 2 1) (stdPelConn_isTotallyIsotropicOn ℤ 2 1)
    (stdPelIdempotentPlus_isSplitPelIdempotent ℤ 2 1) hE hC
    (stdPelBilinForm_bijective ℤ 2 1) (stdPelConnPlusEquiv ℤ 2 1) (stdPelConnMinusEquiv ℤ 2 1)
  exact ⟨stdPelBilinForm_bijective ℤ 2 1, hbal.1, hbal.2.1, hbal.2.2.1, hbal.2.2.2⟩

/-- Non-switched coordinate swap `((c⁺, c⁻), (e⁺, e⁻)) ↦ ((c⁺, c⁻), (e⁻, e⁺))` relating
`nonSwitchedPelBilinForm` to `stdPelBilinForm ℤ 2 1`. -/
def nonSwitchedSwapEquiv :
    (((Fin 2 → ℤ) × (Fin 1 → ℤ)) × ((Fin 2 → ℤ) × (Fin 1 → ℤ))) ≃ₗ[ℤ] StdPelSpace ℤ 2 1 where
  toFun x := (x.1, (x.2.2, x.2.1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := (y.1, (y.2.2, y.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Non-switched signature `(2, 1)` symplectic pairing on `((ℤ² × ℤ) × (ℤ² × ℤ))` in which `e⁺`
is self-adjoint rather than Rosati-switched (`\label{thm:pel-pol-nonswitched-counterexample}`). -/
def nonSwitchedPelBilinForm :
    LinearMap.BilinForm ℤ (((Fin 2 → ℤ) × (Fin 1 → ℤ)) × ((Fin 2 → ℤ) × (Fin 1 → ℤ))) :=
  (stdPelBilinForm ℤ 2 1).comp nonSwitchedSwapEquiv.toLinearMap nonSwitchedSwapEquiv.toLinearMap

/-- Evaluation of `nonSwitchedPelBilinForm`. -/
@[scoped simp]
theorem nonSwitchedPelBilinForm_apply
    (x y : ((Fin 2 → ℤ) × (Fin 1 → ℤ)) × ((Fin 2 → ℤ) × (Fin 1 → ℤ))) :
    nonSwitchedPelBilinForm x y =
      (dotProduct x.1.1 y.2.1 + dotProduct x.1.2 y.2.2) -
        (dotProduct x.2.1 y.1.1 + dotProduct x.2.2 y.1.2) := rfl

/-- **Sharpness of Rosati conjugation switching**: when `e⁺` on a unimodular alternating module of
connected signature `(2, 1)` is self-adjoint (`B (e⁺ x) y = B x (e⁺ y)`) instead of
Rosati-switched, `range e⁺` fails to be totally isotropic and the eigenspace ranks are unbalanced
(`4 ≠ 2`) (`\label{thm:pel-pol-nonswitched-counterexample}`). -/
theorem exists_nonbalanced_ranks_without_rosati_switch :
    let D₀ := ((Fin 2 → ℤ) × (Fin 1 → ℤ)) × ((Fin 2 → ℤ) × (Fin 1 → ℤ))
    ∃ ePlus : D₀ →ₗ[ℤ] D₀,
      nonSwitchedPelBilinForm.IsAlt ∧
      Function.Bijective (nonSwitchedPelBilinForm : D₀ →ₗ[ℤ] Module.Dual ℤ D₀) ∧
      ePlus.comp ePlus = ePlus ∧
      (∀ x y : D₀, nonSwitchedPelBilinForm (ePlus x) y = nonSwitchedPelBilinForm x (ePlus y)) ∧
      ¬ IsTotallyIsotropicOn nonSwitchedPelBilinForm (LinearMap.range ePlus) ∧
      Module.finrank ℤ ↥(LinearMap.range ePlus) ≠
        Module.finrank ℤ ↥(LinearMap.range (pelMinusIdempotent ePlus)) := by
  let D₀ := ((Fin 2 → ℤ) × (Fin 1 → ℤ)) × ((Fin 2 → ℤ) × (Fin 1 → ℤ))
  let eP : D₀ →ₗ[ℤ] D₀ :=
    { toFun := fun x ↦ ((x.1.1, 0), (x.2.1, 0))
      map_add' := fun _ _ ↦ Prod.ext (Prod.ext rfl (add_zero 0).symm)
        (Prod.ext rfl (add_zero 0).symm)
      map_smul' := fun r _ ↦ Prod.ext (Prod.ext rfl (smul_zero r).symm)
        (Prod.ext rfl (smul_zero r).symm) }
  have he : eP.comp eP = eP := by
    ext
    all_goals rfl
  refine ⟨eP, fun x ↦ stdPelBilinForm_isAlt ℤ 2 1 (nonSwitchedSwapEquiv x), ?_, he,
    fun x y ↦ by simp [eP, nonSwitchedPelBilinForm_apply], fun hIso ↦ ?_, ?_⟩
  · have hcomp : (nonSwitchedPelBilinForm : D₀ → Module.Dual ℤ D₀) =
        (dualTransposeLinearEquiv nonSwitchedSwapEquiv) ∘
          ((stdPelBilinForm ℤ 2 1) ∘ nonSwitchedSwapEquiv) := rfl
    rw [hcomp]
    exact (dualTransposeLinearEquiv nonSwitchedSwapEquiv).bijective.comp
      ((stdPelBilinForm_bijective ℤ 2 1).comp nonSwitchedSwapEquiv.bijective)
  · let u : D₀ := ((Pi.single 0 1, 0), (0, 0))
    let v : D₀ := ((0, 0), (Pi.single 0 1, 0))
    have h1 : nonSwitchedPelBilinForm u v = 1 := by simp [u, v, nonSwitchedPelBilinForm_apply]
    exact one_ne_zero (h1.symm.trans (hIso ⟨u, rfl⟩ ⟨v, rfl⟩))
  · let ePos : ↥(LinearMap.range eP) ≃ₗ[ℤ] ((Fin 2 → ℤ) × (Fin 2 → ℤ)) :=
      { toFun := fun z ↦ (z.1.1.1, z.1.2.1), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        invFun := fun p ↦ ⟨((p.1, 0), (p.2, 0)), ⟨((p.1, 0), (p.2, 0)), rfl⟩⟩
        left_inv := fun z ↦ by
          have hz := (mem_range_idempotent_iff he z.1).mp z.2
          exact Subtype.ext (Prod.ext (Prod.ext rfl (congrArg (fun w : D₀ ↦ w.1.2) hz))
            (Prod.ext rfl (congrArg (fun w : D₀ ↦ w.2.2) hz)))
        right_inv := fun _ ↦ rfl }
    let eNeg : ↥(LinearMap.range (pelMinusIdempotent eP)) ≃ₗ[ℤ] ((Fin 1 → ℤ) × (Fin 1 → ℤ)) :=
      { toFun := fun z ↦ (z.1.1.2, z.1.2.2), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
        invFun := fun p ↦ ⟨((0, p.1), (0, p.2)), ⟨((0, p.1), (0, p.2)),
          Prod.ext (Prod.ext (sub_zero 0) (sub_zero p.1)) (Prod.ext (sub_zero 0) (sub_zero p.2))⟩⟩
        left_inv := fun z ↦ by
          have hz := (mem_range_pelMinusIdempotent_iff he z.1).mp z.2
          exact Subtype.ext (Prod.ext (Prod.ext (congrArg (fun w : D₀ ↦ w.1.1) hz).symm rfl)
            (Prod.ext (congrArg (fun w : D₀ ↦ w.2.1) hz).symm rfl))
        right_inv := fun _ ↦ rfl }
    rw [(ePos.trans (finProdFinLinearEquiv 2 2)).finrank_eq,
      (eNeg.trans (finProdFinLinearEquiv 1 1)).finrank_eq,
      Module.finrank_pi, Module.finrank_pi, Fintype.card_fin, Fintype.card_fin]
    decide

end ArithmeticWitnessesAndSharpness

end UnitaryShimura.OrdinaryIgusaTrivialization.PelPolarizationDuality

end
