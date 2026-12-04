module

public import Mathlib.Algebra.Homology.Homotopy
public import PaperLib.AlgebraicTopology.SpectralSequence.FilteredComplex

/-!
# Page Homology, Functoriality, and Filtered Homotopy for Cochain Spectral Sequences

Homological and functorial structure of the spectral pages `(E_r^{p, q}, d_r)` of decreasingly
filtered cochain complexes of `R`-modules:

1. **Incoming differential and page-homology isomorphism (`cochainSpectralPageCongr`,
   `cochainSpectralPageIncomingDiff`, `cochainSpectralPageHomologyEquiv`)**: canonical
   identification `ker d_r / im d_r^{in} ≃ₗ[R] E_{r+1}^{p, q}` between the cohomology of page `r`
   at `(p, q)` and page `r + 1`.
2. **Functoriality of spectral pages (`cochainSpectralPageMap`)**: induced `R`-linear maps on
   `E_r^{p, q}` from filtration-preserving cochain morphisms, with identity, zero, composition,
   and differential-naturality laws.
3. **Filtered cochain homotopy invariance (`cochainSpectralPageMap_eq_of_filteredHomotopyShift`,
   `cochainSpectralPageMap_eq_of_filteredHomotopy`, `cochainSpectralPageMap_eq_of_homotopy`)**:
   a cochain homotopy shifting filtration degree by `-s` induces identical maps on `E_r` for all
   `s + 1 ≤ r`; in particular, shift `-1` identifies induced maps for `2 ≤ r`.
4. **Filtered deformation retracts and submodule subcomplexes (`cochainSpectralPageRetractEquiv`,
   `submoduleCochainComplex`, `restrictedCochainFiltration`,
   `cochainSpectralPageSubmoduleRetractEquiv`)**: `R`-linear page equivalences for `2 ≤ r` from
   shift-`-1` filtered deformation retractions and differential-stable submodule subcomplexes.
5. **Base-case and sharpness witnesses under standard Lean axioms (`unitStepActiveProj`,
   `unitStepContractingHomotopy`, `cochainSpectralPageMap_unitStepActiveProj_eq_zero_of_two_le`,
   `cochainSpectralPageMap_unitStepActiveProj_one_ne_zero`,
   `ker_cochainSpectralPageDiff_unitStep_one_eq_bot`)**: explicit shift-`-1` null-homotopy on
   `unitStepCochainComplex R` vanishing on `E_r` for `2 ≤ r` yet nonzero on `E_1^{0, 0}` over
   every nontrivial ring `R`.

## Main declarations

* `CochainComplex.cochainSpectralPageCongr`, `CochainComplex.cochainSpectralPageIncomingDiff`,
  `CochainComplex.cochainSpectralPageDiff_comp_cochainSpectralPageIncomingDiff`,
  `CochainComplex.cochainSpectralPageMk_surjective`, `CochainComplex.cochainSpectralPageMk_eq_iff`
* `CochainComplex.approxCocycleSuccToKerDiff`, `CochainComplex.cochainSpectralPageHomologyEquiv`,
  `CochainComplex.cochainSpectralPageHomologyEquiv_mk`,
  `CochainComplex.cochainSpectralPageHomologyEquiv_symm_mk`
* `CochainComplex.cochainSpectralPageMap`, `CochainComplex.cochainSpectralPageMap_mk`,
  `CochainComplex.cochainSpectralPageMap_id`, `CochainComplex.cochainSpectralPageMap_comp`,
  `CochainComplex.cochainSpectralPageDiff_comp_cochainSpectralPageMap`
* `CochainComplex.cochainSpectralPageMap_eq_of_filteredHomotopyShift`,
  `CochainComplex.cochainSpectralPageMap_eq_of_filteredHomotopy`,
  `CochainComplex.cochainSpectralPageMap_eq_of_homotopy`
* `CochainComplex.cochainSpectralPageRetractEquiv`, `CochainComplex.submoduleCochainComplex`,
  `CochainComplex.restrictedCochainFiltration`,
  `CochainComplex.cochainSpectralPageSubmoduleRetractEquiv`
* `CochainComplex.unitStepActiveProj`, `CochainComplex.unitStepContractingHomotopy`,
  `CochainComplex.cochainSpectralPageMap_unitStepActiveProj_one_ne_zero`,
  `CochainComplex.ker_cochainSpectralPageDiff_unitStep_one_eq_bot`

## References

* J. McCleary, *A User's Guide to Spectral Sequences*, 2nd ed., Cambridge Studies in Advanced
  Mathematics 58, Cambridge University Press, 2001, Chapter 2 and Chapter 3.
-/

@[expose] public section

universe v u
open CategoryTheory

namespace CochainComplex

section PrivateHelpers
variable {R : Type u} [Ring R]

private lemma d_mem_transport (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (K.X n)) {n m m' p p' : ℤ} (hm : m = m') (hp : p = p')
    {x : K.X n} (hx : (K.d n m).hom x ∈ F p m) : (K.d n m').hom x ∈ F p' m' := by
  subst hm hp; exact hx

private lemma d_XIsoOfEq_hom_apply (K : CochainComplex (ModuleCat.{v} R) ℤ) {n n' : ℤ}
    (hn : n = n') (m : ℤ) (x : K.X n) :
    (K.d n' m).hom ((K.XIsoOfEq hn).hom.hom x) = (K.d n m).hom x := by subst hn; simp

private lemma XIsoOfEq_hom_d_eq (K : CochainComplex (ModuleCat.{v} R) ℤ) {n n' m m' : ℤ}
    (hn : n = n') (hm : m = m') (x : K.X n) :
    (K.XIsoOfEq hm).hom.hom ((K.d n m).hom x) = (K.d n' m').hom ((K.XIsoOfEq hn).hom.hom x) := by
  subst hn hm; simp

private lemma XIsoOfEq_hom_d_XIsoOfEq_inv (K : CochainComplex (ModuleCat.{v} R) ℤ)
    {n n' m m' : ℤ} (hn : n = n') (hm : m = m') (x : K.X n') :
    (K.XIsoOfEq hm).hom.hom ((K.d n m).hom ((K.XIsoOfEq hn).inv.hom x)) =
      (K.d n' m').hom x := by subst hn hm; simp

private lemma hom_d_apply {K₁ K₂ : CochainComplex (ModuleCat.{v} R) ℤ} (f : K₁ ⟶ K₂) (n m : ℤ)
    (x : K₁.X n) : (K₂.d n m).hom ((f.f n).hom x) = (f.f m).hom ((K₁.d n m).hom x) := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, f.comm, ModuleCat.hom_comp,
    LinearMap.comp_apply]

private lemma hom_XIsoOfEq_apply {K₁ K₂ : CochainComplex (ModuleCat.{v} R) ℤ} (f : K₁ ⟶ K₂)
    {n n' : ℤ} (h : n = n') (x : K₁.X n) :
    (f.f n').hom ((K₁.XIsoOfEq h).hom.hom x) = (K₂.XIsoOfEq h).hom.hom ((f.f n).hom x) := by
  subst h; simp

private def approxCocycleIn (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (K.X n)) (r p n : ℤ) : Submodule R (K.X n) :=
  F p n ⊓ (F (p + r) (n + 1)).comap (K.d n (n + 1)).hom

private def approxCoboundaryDenomIn (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (K.X n)) (r p n : ℤ) : Submodule R (K.X n) :=
  approxCocycleIn K F (r - 1) (p + 1) n ⊔
    (approxCocycleIn K F (r - 1) (p - r + 1) (n - 1)).map (K.d (n - 1) n).hom

private lemma approxCocycle_map_XIsoOfEq (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (K.X n)) (r p q n : ℤ) (h : p + q = n) :
    (approxCocycle K F r p q).map (K.XIsoOfEq h).hom.hom = approxCocycleIn K F r p n := by
  subst h; ext x; simp [approxCocycleIn]

private lemma approxCocycle_congr (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (K.X n)) {r r' p p' q q' : ℤ} (hr : r = r') (hp : p = p')
    (hq : q = q') :
    (approxCocycle K F r p q).map (K.XIsoOfEq (by subst hp hq; rfl : p + q = p' + q')).hom.hom =
      approxCocycle K F r' p' q' := by subst hr hp hq; simp

private lemma approxCoboundaryDenom_eq_in (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (K.X n)) (r p q : ℤ) :
    approxCoboundaryDenom K F r p q = approxCoboundaryDenomIn K F r p (p + q) := by
  rw [approxCoboundaryDenom_def, approxCoboundaryDenomIn, approxCocycle_map_XIsoOfEq]; congr 1
  rw [← approxCocycle_map_XIsoOfEq K F (r - 1) (p - r + 1) (q + r - 2) (p + q - 1) (by lia),
    ← Submodule.map_comp, ← ModuleCat.hom_comp, HomologicalComplex.XIsoOfEq_hom_comp_d]

private lemma XIsoOfEq_inv_mem_approxCocycle (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (K.X n)) {r p q n : ℤ} (h : p + q = n) {x : K.X n}
    (hx : x ∈ approxCocycleIn K F r p n) :
    (K.XIsoOfEq h).inv.hom x ∈ approxCocycle K F r p q := by
  subst h; simpa [approxCocycleIn] using hx

private lemma XIsoOfEq_hom_mem_approxCocycleIn (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (K.X n)) {r r' p p' n n' : ℤ} (hr : r = r') (hp : p = p')
    (hn : n = n') {x : K.X n} (hx : x ∈ approxCocycleIn K F r p n) :
    (K.XIsoOfEq hn).hom.hom x ∈ approxCocycleIn K F r' p' n' := by subst hr hp hn; simpa using hx
end PrivateHelpers

/-! ### 1. Incoming Differential and Page-Homology Isomorphism -/

section IncomingAndPageHomology
variable {R : Type u} [Ring R] (K : CochainComplex (ModuleCat.{v} R) ℤ)
  (F : ℤ → ∀ n : ℤ, Submodule R (K.X n))

/-- Surjectivity of the quotient projection `Z_r^{p, q} →ₗ[R] E_r^{p, q}`. -/
theorem cochainSpectralPageMk_surjective (r p q : ℤ) :
    Function.Surjective (cochainSpectralPageMk K F r p q) := Submodule.Quotient.mk_surjective _

/-- Two approximate cocycles represent the same class in `E_r^{p, q}` iff their difference lies in
`approxCoboundaryDenom K F r p q`. -/
theorem cochainSpectralPageMk_eq_iff {r p q : ℤ} {x y : approxCocycle K F r p q} :
    cochainSpectralPageMk K F r p q x = cochainSpectralPageMk K F r p q y ↔
      x.1 - y.1 ∈ approxCoboundaryDenom K F r p q := by
  rw [← sub_eq_zero, ← map_sub, cochainSpectralPageMk_eq_zero_iff]; rfl

/-- Linear equivalence between `cochainSpectralPage` modules along index equalities. -/
def cochainSpectralPageCongr {r r' p p' q q' : ℤ} (hr : r = r') (hp : p = p') (hq : q = q') :
    cochainSpectralPage K F r p q ≃ₗ[R] cochainSpectralPage K F r' p' q' := by
  subst hr hp hq; exact LinearEquiv.refl R _

@[simp] theorem cochainSpectralPageCongr_mk {r r' p p' q q' : ℤ} (hr : r = r') (hp : p = p')
    (hq : q = q') (x : approxCocycle K F r p q) :
    cochainSpectralPageCongr K F hr hp hq (cochainSpectralPageMk K F r p q x) =
      cochainSpectralPageMk K F r' p' q'
        ⟨(K.XIsoOfEq (by subst hp hq; rfl)).hom.hom x.1, by subst hr hp hq; simp [x.2]⟩ := by
  subst hr hp hq; rfl

@[simp] theorem cochainSpectralPageCongr_refl (r p q : ℤ) :
    cochainSpectralPageCongr K F (rfl : r = r) (rfl : p = p) (rfl : q = q) =
      LinearEquiv.refl R _ := rfl

/-- Incoming page-`r` differential `E_r^{p - r, q + r - 1} →ₗ[R] E_r^{p, q}`. -/
def cochainSpectralPageIncomingDiff (r p q : ℤ) :
    cochainSpectralPage K F r (p - r) (q + r - 1) →ₗ[R] cochainSpectralPage K F r p q :=
  (cochainSpectralPageCongr K F rfl (by lia) (by lia)).toLinearMap.comp
    (cochainSpectralPageDiff K F r (p - r) (q + r - 1))

/-- Definitional unfolding of `cochainSpectralPageIncomingDiff`. -/
theorem cochainSpectralPageIncomingDiff_def (r p q : ℤ) :
    cochainSpectralPageIncomingDiff K F r p q =
      (cochainSpectralPageCongr K F rfl (by lia) (by lia)).toLinearMap.comp
        (cochainSpectralPageDiff K F r (p - r) (q + r - 1)) := rfl

@[simp] theorem cochainSpectralPageIncomingDiff_mk (r p q : ℤ)
    (x : approxCocycle K F r (p - r) (q + r - 1)) :
    cochainSpectralPageIncomingDiff K F r p q
        (cochainSpectralPageMk K F r (p - r) (q + r - 1) x) =
      cochainSpectralPageMk K F r p q
        ⟨(K.XIsoOfEq (by lia : ((p - r) + r) + ((q + r - 1) - r + 1) = p + q)).hom.hom
            ((K.d ((p - r) + (q + r - 1)) (((p - r) + r) + ((q + r - 1) - r + 1))).hom x.1), by
          rw [← approxCocycle_congr K F rfl (by lia : (p - r) + r = p)
            (by lia : (q + r - 1) - r + 1 = q)]
          exact ⟨_, d_mem_approxCocycle K F r (p - r) (q + r - 1) x.2, rfl⟩⟩ := by
  rw [cochainSpectralPageIncomingDiff_def, LinearMap.comp_apply, cochainSpectralPageDiff_mk,
    LinearEquiv.coe_coe, cochainSpectralPageCongr_mk]

/-- Composition `d_r ∘ d_r^{in} = 0` of outgoing and incoming page-`r` differentials. -/
@[simp] theorem cochainSpectralPageDiff_comp_cochainSpectralPageIncomingDiff (r p q : ℤ) :
    (cochainSpectralPageDiff K F r p q).comp (cochainSpectralPageIncomingDiff K F r p q) = 0 := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨x, rfl⟩ := cochainSpectralPageMk_surjective K F r (p - r) (q + r - 1) z
  rw [LinearMap.comp_apply, cochainSpectralPageIncomingDiff_mk, cochainSpectralPageDiff_mk,
    LinearMap.zero_apply, cochainSpectralPageMk_eq_zero_iff]
  dsimp; rw [d_XIsoOfEq_hom_apply, K.d_comp_d_apply]; exact zero_mem _

section WithFiltration
variable [IsCochainFiltration K F]

/-- Antitonicity of `Z_r^{p, q}` in the filtration index `p` along fixed total degree `p + q`. -/
theorem approxCocycle_anti_p {p p' q q' : ℤ} (r : ℤ) (hpp' : p ≤ p') (hpq : p' + q' = p + q) :
    (approxCocycle K F r p' q').map (K.XIsoOfEq hpq).hom.hom ≤ approxCocycle K F r p q := by
  rw [approxCocycle_map_XIsoOfEq K F r p' q' (p + q) hpq]
  exact fun _ hx ↦
    ⟨IsCochainFiltration.anti hpp' _ hx.1, IsCochainFiltration.anti (by lia) _ hx.2⟩

/-- Canonical map `Z_{r+1}^{p, q} →ₗ[R] ker(d_r^{p, q})` sending an `(r + 1)`-approximate cocycle
to its `d_r`-closed class on page `r`. -/
def approxCocycleSuccToKerDiff (r p q : ℤ) :
    approxCocycle K F (r + 1) p q →ₗ[R] LinearMap.ker (cochainSpectralPageDiff K F r p q) :=
  ((cochainSpectralPageMk K F r p q).comp
    (Submodule.inclusion (approxCocycle_antitone_r K F (by lia) p q))).codRestrict _
    fun ⟨x, hx⟩ ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.inclusion_apply,
        cochainSpectralPageDiff_mk, cochainSpectralPageMk_eq_zero_iff,
        approxCoboundaryDenom_eq_in]
      refine Submodule.mem_sup_left ⟨d_mem_transport K F (by lia) (by lia) hx.2, ?_⟩
      change (K.d _ _).hom ((K.d _ _).hom x) ∈ F _ _; rw [K.d_comp_d_apply]; exact zero_mem _

@[simp] theorem coe_approxCocycleSuccToKerDiff_apply (r p q : ℤ)
    (x : approxCocycle K F (r + 1) p q) :
    (approxCocycleSuccToKerDiff K F r p q x : cochainSpectralPage K F r p q) =
      cochainSpectralPageMk K F r p q ⟨x.1, approxCocycle_antitone_r K F (by lia) p q x.2⟩ := rfl

/-- Surjectivity of `Z_{r+1}^{p, q} →ₗ[R] ker(d_r^{p, q}) / im(d_r^{in})`. -/
theorem approxCocycleSuccToPageHomology_surjective (r p q : ℤ) :
    Function.Surjective (Submodule.mkQ
      ((LinearMap.range (cochainSpectralPageIncomingDiff K F r p q)).comap
        (LinearMap.ker (cochainSpectralPageDiff K F r p q)).subtype) ∘ₗ
      approxCocycleSuccToKerDiff K F r p q) := by
  rintro w; obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  obtain ⟨⟨x, hx⟩, rfl⟩ := cochainSpectralPageMk_surjective K F r p q z
  have hz' : cochainSpectralPageDiff K F r p q (cochainSpectralPageMk K F r p q ⟨x, hx⟩) = 0 := hz
  rw [cochainSpectralPageDiff_mk, cochainSpectralPageMk_eq_zero_iff,
    approxCoboundaryDenom_eq_in] at hz'
  rcases Submodule.mem_sup.1 hz' with ⟨u, hu, _, ⟨y, hy, rfl⟩, hdu⟩; dsimp at hdu
  have hy_deg : (p + r) + (q - r + 1) - 1 = p + q := by lia
  let y' : K.X (p + q) := (K.XIsoOfEq hy_deg).hom.hom y
  have hy'_mem := XIsoOfEq_hom_mem_approxCocycleIn K F rfl (by lia : (p + r) - r + 1 = p + 1)
    hy_deg hy
  have hx_sub : x - y' ∈ approxCocycle K F (r + 1) p q :=
    ⟨sub_mem hx.1 (IsCochainFiltration.anti (by lia) _ hy'_mem.1),
      d_mem_transport K F (by lia) (by lia) ((by
        rw [map_sub, d_XIsoOfEq_hom_apply, ← hdu, add_sub_cancel_right] :
          (K.d (p + q) ((p + r) + (q - r + 1))).hom (x - y') = u) ▸ hu.1)⟩
  refine ⟨⟨x - y', hx_sub⟩, congrArg Submodule.Quotient.mk (Subtype.ext ?_)⟩
  change cochainSpectralPageMk K F r p q ⟨x - y', _⟩ = cochainSpectralPageMk K F r p q ⟨x, hx⟩
  rw [cochainSpectralPageMk_eq_iff]; change (x - y') - x ∈ approxCoboundaryDenom K F r p q
  rw [sub_sub_cancel_left, approxCoboundaryDenom_eq_in]
  exact neg_mem (Submodule.mem_sup_left hy'_mem)

/-- The kernel of `Z_{r+1}^{p, q} →ₗ[R] ker(d_r^{p, q}) / im(d_r^{in})` equals
`approxCoboundaryDenom K F (r + 1) p q`. -/
theorem ker_approxCocycleSuccToPageHomology (r p q : ℤ) :
    LinearMap.ker (Submodule.mkQ
      ((LinearMap.range (cochainSpectralPageIncomingDiff K F r p q)).comap
        (LinearMap.ker (cochainSpectralPageDiff K F r p q)).subtype) ∘ₗ
      approxCocycleSuccToKerDiff K F r p q) =
      (approxCoboundaryDenom K F (r + 1) p q).comap (approxCocycle K F (r + 1) p q).subtype := by
  ext ⟨x, hx⟩
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_comap, Submodule.coe_subtype]
  have hx_r : x ∈ approxCocycle K F r p q := approxCocycle_antitone_r K F (by lia) p q hx
  change cochainSpectralPageMk K F r p q ⟨x, hx_r⟩ ∈
      LinearMap.range (cochainSpectralPageIncomingDiff K F r p q) ↔
    x ∈ approxCoboundaryDenom K F (r + 1) p q
  rw [approxCoboundaryDenom_eq_in]; refine ⟨?_, fun hxD ↦ ?_⟩
  · rintro ⟨z, hz⟩; obtain ⟨⟨w, hw⟩, rfl⟩ := cochainSpectralPageMk_surjective K F r _ _ z
    rw [cochainSpectralPageIncomingDiff_mk, cochainSpectralPageMk_eq_iff,
      approxCoboundaryDenom_eq_in] at hz
    rcases Submodule.mem_sup.1 hz with ⟨u, hu, _, ⟨v, hv, rfl⟩, huv⟩
    let w' : K.X (p + q - 1) :=
      (K.XIsoOfEq (by lia : (p - r) + (q + r - 1) = p + q - 1)).hom.hom w
    have hw'_mem : w' ∈ approxCocycleIn K F r (p - r) (p + q - 1) := by
      rw [← approxCocycle_map_XIsoOfEq K F r (p - r) (q + r - 1) _ (by lia)]; exact ⟨w, hw, rfl⟩
    dsimp at huv; rw [XIsoOfEq_hom_d_eq K (by lia : (p - r) + (q + r - 1) = p + q - 1) _ w] at huv
    have hv_mem : v ∈ approxCocycleIn K F r (p - r) (p + q - 1) :=
      ⟨IsCochainFiltration.anti (by lia) _ hv.1, d_mem_transport K F rfl (by lia) hv.2⟩
    have hx_eq : x = -u + (K.d (p + q - 1) (p + q)).hom (w' - v) := by rw [map_sub]; grind
    have hu_mem : -u ∈ approxCocycleIn K F r (p + 1) (p + q) := ⟨neg_mem hu.1, by
      change (K.d (p + q) (p + q + 1)).hom (-u) ∈ F ((p + 1) + r) (p + q + 1)
      rw [show (K.d (p + q) (p + q + 1)).hom (-u) = (K.d (p + q) (p + q + 1)).hom x by
        rw [hx_eq, map_add, K.d_comp_d_apply, add_zero]]
      exact d_mem_transport K F rfl (by lia) hx.2⟩
    rw [hx_eq, approxCoboundaryDenomIn]
    exact add_mem (Submodule.mem_sup_left (by simpa [show r + 1 - 1 = r by lia] using hu_mem))
      (Submodule.mem_sup_right ⟨w' - v, by
        simpa [show r + 1 - 1 = r by lia, show p - (r + 1) + 1 = p - r by lia] using
          sub_mem hw'_mem hv_mem, rfl⟩)
  · rw [approxCoboundaryDenomIn] at hxD
    rcases Submodule.mem_sup.1 hxD with ⟨u, hu, _, ⟨w, hw, rfl⟩, hsum⟩
    have hw_deg : (p - r) + (q + r - 1) = p + q - 1 := by lia
    have hw₀ := XIsoOfEq_inv_mem_approxCocycle K F hw_deg
      (by simpa [show r + 1 - 1 = r by lia, show p - (r + 1) + 1 = p - r by lia] using hw)
    refine ⟨cochainSpectralPageMk K F r (p - r) (q + r - 1) ⟨(K.XIsoOfEq hw_deg).inv.hom w, hw₀⟩,
      ?_⟩
    rw [cochainSpectralPageIncomingDiff_mk, cochainSpectralPageMk_eq_iff,
      approxCoboundaryDenom_eq_in]; dsimp
    rw [XIsoOfEq_hom_d_XIsoOfEq_inv K hw_deg (by lia), ← hsum,
      show (K.d (p + q - 1) (p + q)).hom w - (u + (K.d (p + q - 1) (p + q)).hom w) = -u by abel]
    have hu' : u ∈ approxCocycleIn K F r (p + 1) (p + q) := by
      simpa [show r + 1 - 1 = r by lia] using hu
    exact neg_mem (Submodule.mem_sup_left ⟨hu'.1, IsCochainFiltration.anti (by lia) _ hu'.2⟩)

/-- Canonical `R`-linear isomorphism `ker(d_r^{p, q}) / im(d_r^{in}) ≃ₗ[R] E_{r+1}^{p, q}`
identifying the cohomology of page `r` at `(p, q)` with page `r + 1`. -/
noncomputable def cochainSpectralPageHomologyEquiv (r p q : ℤ) :
    (LinearMap.ker (cochainSpectralPageDiff K F r p q) ⧸
        (LinearMap.range (cochainSpectralPageIncomingDiff K F r p q)).comap
          (LinearMap.ker (cochainSpectralPageDiff K F r p q)).subtype) ≃ₗ[R]
      cochainSpectralPage K F (r + 1) p q :=
  ((Submodule.mkQ _ ∘ₗ approxCocycleSuccToKerDiff K F r p q).quotKerEquivOfSurjective
      (approxCocycleSuccToPageHomology_surjective K F r p q)).symm.trans
    (Submodule.quotEquivOfEq _ _ (ker_approxCocycleSuccToPageHomology K F r p q))

@[simp] theorem cochainSpectralPageHomologyEquiv_symm_mk (r p q : ℤ)
    (x : approxCocycle K F (r + 1) p q) :
    (cochainSpectralPageHomologyEquiv K F r p q).symm (cochainSpectralPageMk K F (r + 1) p q x) =
      Submodule.Quotient.mk (approxCocycleSuccToKerDiff K F r p q x) := rfl

@[simp] theorem cochainSpectralPageHomologyEquiv_mk (r p q : ℤ)
    (x : approxCocycle K F (r + 1) p q) :
    cochainSpectralPageHomologyEquiv K F r p q
        (Submodule.Quotient.mk (approxCocycleSuccToKerDiff K F r p q x)) =
      cochainSpectralPageMk K F (r + 1) p q x := by
  rw [← cochainSpectralPageHomologyEquiv_symm_mk, LinearEquiv.apply_symm_apply]

/-- Evaluation of `cochainSpectralPageHomologyEquiv` on a page-`r` cocycle representative `x` that
already lies in `Z_{r+1}^{p, q}`. -/
theorem cochainSpectralPageHomologyEquiv_mk_of_mem (r p q : ℤ) {x : K.X (p + q)}
    (hx_r : x ∈ approxCocycle K F r p q)
    (hker : cochainSpectralPageMk K F r p q ⟨x, hx_r⟩ ∈
      LinearMap.ker (cochainSpectralPageDiff K F r p q))
    (hx : x ∈ approxCocycle K F (r + 1) p q) :
    cochainSpectralPageHomologyEquiv K F r p q
        (Submodule.Quotient.mk ⟨cochainSpectralPageMk K F r p q ⟨x, hx_r⟩, hker⟩) =
      cochainSpectralPageMk K F (r + 1) p q ⟨x, hx⟩ := by
  have heq : (⟨cochainSpectralPageMk K F r p q ⟨x, hx_r⟩, hker⟩ :
      LinearMap.ker (cochainSpectralPageDiff K F r p q)) =
      approxCocycleSuccToKerDiff K F r p q ⟨x, hx⟩ := Subtype.ext rfl
  rw [heq, cochainSpectralPageHomologyEquiv_mk]
end WithFiltration
end IncomingAndPageHomology

/-! ### 2. Functoriality of Cochain Spectral Pages -/

section Functoriality
variable {R : Type u} [Ring R]

section SingleMorphism
variable {K₁ K₂ : CochainComplex (ModuleCat.{v} R) ℤ}
  (F₁ : ℤ → ∀ n : ℤ, Submodule R (K₁.X n)) (F₂ : ℤ → ∀ n : ℤ, Submodule R (K₂.X n))

/-- A filtration-preserving cochain morphism maps `Z_r^{p, q}(K₁)` into `Z_r^{p, q}(K₂)`. -/
theorem map_mem_approxCocycle (f : K₁ ⟶ K₂)
    (hf : ∀ p n : ℤ, (F₁ p n).map (f.f n).hom ≤ F₂ p n) (r p q : ℤ) {x : K₁.X (p + q)}
    (hx : x ∈ approxCocycle K₁ F₁ r p q) :
    (f.f (p + q)).hom x ∈ approxCocycle K₂ F₂ r p q := by
  rw [mem_approxCocycle_iff] at hx ⊢
  exact ⟨hf p (p + q) ⟨x, hx.1, rfl⟩,
    hom_d_apply f (p + q) (p + q + 1) x ▸ hf (p + r) (p + q + 1) ⟨_, hx.2, rfl⟩⟩

/-- A filtration-preserving cochain morphism maps `approxCoboundaryDenom K₁ F₁ r p q` into
`approxCoboundaryDenom K₂ F₂ r p q`. -/
theorem map_mem_approxCoboundaryDenom (f : K₁ ⟶ K₂)
    (hf : ∀ p n : ℤ, (F₁ p n).map (f.f n).hom ≤ F₂ p n) (r p q : ℤ) {x : K₁.X (p + q)}
    (hx : x ∈ approxCoboundaryDenom K₁ F₁ r p q) :
    (f.f (p + q)).hom x ∈ approxCoboundaryDenom K₂ F₂ r p q := by
  rw [approxCoboundaryDenom_def] at hx ⊢
  rcases Submodule.mem_sup.1 hx with ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
  rw [map_add, hom_XIsoOfEq_apply, ← hom_d_apply]
  exact add_mem (Submodule.mem_sup_left ⟨_, map_mem_approxCocycle F₁ F₂ f hf _ _ _ hy, rfl⟩)
    (Submodule.mem_sup_right ⟨_, map_mem_approxCocycle F₁ F₂ f hf _ _ _ hz, rfl⟩)

/-- Induced `R`-linear map `E_r^{p, q}(f)` of a filtration-preserving cochain morphism `f`. -/
def cochainSpectralPageMap (f : K₁ ⟶ K₂) (hf : ∀ p n : ℤ, (F₁ p n).map (f.f n).hom ≤ F₂ p n)
    (r p q : ℤ) : cochainSpectralPage K₁ F₁ r p q →ₗ[R] cochainSpectralPage K₂ F₂ r p q :=
  Submodule.mapQ _ _
    (((f.f (p + q)).hom.comp (approxCocycle K₁ F₁ r p q).subtype).codRestrict _
      fun ⟨_, hx⟩ ↦ map_mem_approxCocycle F₁ F₂ f hf r p q hx)
    fun ⟨_, _⟩ hxD ↦ map_mem_approxCoboundaryDenom F₁ F₂ f hf r p q hxD

/-- Definitional unfolding of `cochainSpectralPageMap`. -/
theorem cochainSpectralPageMap_def (f : K₁ ⟶ K₂)
    (hf : ∀ p n : ℤ, (F₁ p n).map (f.f n).hom ≤ F₂ p n) (r p q : ℤ) :
    cochainSpectralPageMap F₁ F₂ f hf r p q =
      Submodule.mapQ _ _
        (((f.f (p + q)).hom.comp (approxCocycle K₁ F₁ r p q).subtype).codRestrict _
          fun ⟨_, hx⟩ ↦ map_mem_approxCocycle F₁ F₂ f hf r p q hx)
        fun ⟨_, _⟩ hxD ↦ map_mem_approxCoboundaryDenom F₁ F₂ f hf r p q hxD := rfl

@[simp, grind =] theorem cochainSpectralPageMap_mk (f : K₁ ⟶ K₂)
    (hf : ∀ p n : ℤ, (F₁ p n).map (f.f n).hom ≤ F₂ p n) (r p q : ℤ)
    (x : approxCocycle K₁ F₁ r p q) :
    cochainSpectralPageMap F₁ F₂ f hf r p q (cochainSpectralPageMk K₁ F₁ r p q x) =
      cochainSpectralPageMk K₂ F₂ r p q
        ⟨(f.f (p + q)).hom x.1, map_mem_approxCocycle F₁ F₂ f hf r p q x.2⟩ := rfl

/-- Naturality `d_r ∘ E_r(f) = E_r(f) ∘ d_r` of the cochain spectral differential. -/
theorem cochainSpectralPageDiff_comp_cochainSpectralPageMap (f : K₁ ⟶ K₂)
    (hf : ∀ p n : ℤ, (F₁ p n).map (f.f n).hom ≤ F₂ p n) (r p q : ℤ) :
    (cochainSpectralPageDiff K₂ F₂ r p q).comp (cochainSpectralPageMap F₁ F₂ f hf r p q) =
      (cochainSpectralPageMap F₁ F₂ f hf r (p + r) (q - r + 1)).comp
        (cochainSpectralPageDiff K₁ F₁ r p q) := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨x, rfl⟩ := cochainSpectralPageMk_surjective K₁ F₁ r p q z; simp [hom_d_apply]

/-- Elementwise naturality `d_r (E_r(f) z) = E_r(f) (d_r z)`. -/
theorem cochainSpectralPageDiff_cochainSpectralPageMap (f : K₁ ⟶ K₂)
    (hf : ∀ p n : ℤ, (F₁ p n).map (f.f n).hom ≤ F₂ p n) (r p q : ℤ)
    (z : cochainSpectralPage K₁ F₁ r p q) :
    cochainSpectralPageDiff K₂ F₂ r p q (cochainSpectralPageMap F₁ F₂ f hf r p q z) =
      cochainSpectralPageMap F₁ F₂ f hf r (p + r) (q - r + 1)
        (cochainSpectralPageDiff K₁ F₁ r p q z) := by
  rw [← LinearMap.comp_apply, cochainSpectralPageDiff_comp_cochainSpectralPageMap,
    LinearMap.comp_apply]
end SingleMorphism

/-- Two filtration-preserving cochain morphisms agreeing on `Z_r^{p, q}(K₁)` induce the same map
on `E_r^{p, q}`. -/
theorem cochainSpectralPageMap_congr_hom {K₁ K₂ : CochainComplex (ModuleCat.{v} R) ℤ}
    (F₁ : ℤ → ∀ n : ℤ, Submodule R (K₁.X n)) (F₂ : ℤ → ∀ n : ℤ, Submodule R (K₂.X n))
    (f g : K₁ ⟶ K₂) (hf : ∀ p n : ℤ, (F₁ p n).map (f.f n).hom ≤ F₂ p n)
    (hg : ∀ p n : ℤ, (F₁ p n).map (g.f n).hom ≤ F₂ p n) (r p q : ℤ)
    (hfg : ∀ x : K₁.X (p + q), x ∈ approxCocycle K₁ F₁ r p q →
      (f.f (p + q)).hom x = (g.f (p + q)).hom x) :
    cochainSpectralPageMap F₁ F₂ f hf r p q = cochainSpectralPageMap F₁ F₂ g hg r p q := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := cochainSpectralPageMk_surjective K₁ F₁ r p q z; simp [hfg x hx]

@[simp] theorem cochainSpectralPageMap_id {K : CochainComplex (ModuleCat.{v} R) ℤ}
    (F : ℤ → ∀ n : ℤ, Submodule R (K.X n))
    (hid : ∀ p n : ℤ, (F p n).map (((𝟙 K : K ⟶ K).f n)).hom ≤ F p n) (r p q : ℤ) :
    cochainSpectralPageMap F F (𝟙 K) hid r p q = LinearMap.id := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨x, rfl⟩ := cochainSpectralPageMk_surjective K F r p q z; simp

@[simp] theorem cochainSpectralPageMap_zero {K₁ K₂ : CochainComplex (ModuleCat.{v} R) ℤ}
    (F₁ : ℤ → ∀ n : ℤ, Submodule R (K₁.X n)) (F₂ : ℤ → ∀ n : ℤ, Submodule R (K₂.X n))
    (h0 : ∀ p n : ℤ, (F₁ p n).map (((0 : K₁ ⟶ K₂).f n)).hom ≤ F₂ p n) (r p q : ℤ) :
    cochainSpectralPageMap F₁ F₂ (0 : K₁ ⟶ K₂) h0 r p q = 0 := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨x, rfl⟩ := cochainSpectralPageMk_surjective K₁ F₁ r p q z; simp

@[simp] theorem cochainSpectralPageMap_comp {K₁ K₂ K₃ : CochainComplex (ModuleCat.{v} R) ℤ}
    (F₁ : ℤ → ∀ n : ℤ, Submodule R (K₁.X n)) (F₂ : ℤ → ∀ n : ℤ, Submodule R (K₂.X n))
    (F₃ : ℤ → ∀ n : ℤ, Submodule R (K₃.X n)) (f : K₁ ⟶ K₂) (g : K₂ ⟶ K₃)
    (hf : ∀ p n : ℤ, (F₁ p n).map (f.f n).hom ≤ F₂ p n)
    (hg : ∀ p n : ℤ, (F₂ p n).map (g.f n).hom ≤ F₃ p n) (r p q : ℤ) :
    (cochainSpectralPageMap F₂ F₃ g hg r p q).comp (cochainSpectralPageMap F₁ F₂ f hf r p q) =
      cochainSpectralPageMap F₁ F₃ (f ≫ g)
        (fun p' n' ↦ by rintro _ ⟨x, hx, rfl⟩; exact hg p' n' ⟨_, hf p' n' ⟨x, hx, rfl⟩, rfl⟩)
        r p q := by
  refine LinearMap.ext fun z ↦ ?_
  obtain ⟨x, rfl⟩ := cochainSpectralPageMk_surjective K₁ F₁ r p q z; simp

@[simp] theorem cochainSpectralPageMap_comp_apply {K₁ K₂ K₃ : CochainComplex (ModuleCat.{v} R) ℤ}
    (F₁ : ℤ → ∀ n : ℤ, Submodule R (K₁.X n)) (F₂ : ℤ → ∀ n : ℤ, Submodule R (K₂.X n))
    (F₃ : ℤ → ∀ n : ℤ, Submodule R (K₃.X n)) (f : K₁ ⟶ K₂) (g : K₂ ⟶ K₃)
    (hf : ∀ p n : ℤ, (F₁ p n).map (f.f n).hom ≤ F₂ p n)
    (hg : ∀ p n : ℤ, (F₂ p n).map (g.f n).hom ≤ F₃ p n) (r p q : ℤ)
    (z : cochainSpectralPage K₁ F₁ r p q) :
    cochainSpectralPageMap F₂ F₃ g hg r p q (cochainSpectralPageMap F₁ F₂ f hf r p q z) =
      cochainSpectralPageMap F₁ F₃ (f ≫ g)
        (fun p' n' ↦ by rintro _ ⟨x, hx, rfl⟩; exact hg p' n' ⟨_, hf p' n' ⟨x, hx, rfl⟩, rfl⟩)
        r p q z := by rw [← LinearMap.comp_apply, cochainSpectralPageMap_comp]
end Functoriality

/-! ### 3. Filtered Cochain Homotopy Invariance -/

section FilteredHomotopy
variable {R : Type u} [Ring R] {K₁ K₂ : CochainComplex (ModuleCat.{v} R) ℤ}
  (F₁ : ℤ → ∀ n : ℤ, Submodule R (K₁.X n)) (F₂ : ℤ → ∀ n : ℤ, Submodule R (K₂.X n))
  [IsCochainFiltration K₂ F₂]

/-- Filtered cochain homotopy invariance of arbitrary integer shift `-s`: if `f, g : K₁ ⟶ K₂`
preserve filtrations and are related by degree-`-1` linear maps `H` shifting filtration level by
`-s`, then `E_r(f) = E_r(g)` for all pages `r` with `s + 1 ≤ r`. -/
theorem cochainSpectralPageMap_eq_of_filteredHomotopyShift (f g : K₁ ⟶ K₂)
    (hf : ∀ p n : ℤ, (F₁ p n).map (f.f n).hom ≤ F₂ p n)
    (hg : ∀ p n : ℤ, (F₁ p n).map (g.f n).hom ≤ F₂ p n) (s : ℤ)
    (H : ∀ n m : ℤ, m + 1 = n → K₁.X n →ₗ[R] K₂.X m)
    (hH : ∀ (n : ℤ) (x : K₁.X n), (f.f n).hom x - (g.f n).hom x =
      (K₂.d (n - 1) n).hom (H n (n - 1) (by lia) x) +
        H (n + 1) n (by lia) ((K₁.d n (n + 1)).hom x))
    (hHF : ∀ (p n m : ℤ) (hnm : m + 1 = n) {x : K₁.X n}, x ∈ F₁ p n → H n m hnm x ∈ F₂ (p - s) m)
    {r : ℤ} (hs : s + 1 ≤ r) (p q : ℤ) :
    cochainSpectralPageMap F₁ F₂ f hf r p q = cochainSpectralPageMap F₁ F₂ g hg r p q := by
  refine LinearMap.ext fun w ↦ ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := cochainSpectralPageMk_surjective K₁ F₁ r p q w
  rw [cochainSpectralPageMap_mk, cochainSpectralPageMap_mk, cochainSpectralPageMk_eq_iff,
    approxCoboundaryDenom_eq_in]; dsimp; rw [mem_approxCocycle_iff] at hx
  let y : K₂.X (p + q - 1) := H (p + q) (p + q - 1) (by lia) x
  let z : K₂.X (p + q) := H (p + q + 1) (p + q) (by lia) ((K₁.d (p + q) (p + q + 1)).hom x)
  have hxy : (f.f (p + q)).hom x - (g.f (p + q)).hom x =
      z + (K₂.d (p + q - 1) (p + q)).hom y := (hH (p + q) x).trans (add_comm _ _)
  have hz_p1 : z ∈ F₂ (p + 1) (p + q) :=
    IsCochainFiltration.anti (by lia) _ (hHF (p + r) (p + q + 1) (p + q) (by lia) hx.2)
  have hz_p : z ∈ F₂ p (p + q) := IsCochainFiltration.anti (by lia) _ hz_p1
  have hy_cocycle : y ∈ approxCocycleIn K₂ F₂ (r - 1) (p - r + 1) (p + q - 1) := by
    refine ⟨IsCochainFiltration.anti (by lia) _ (hHF p (p + q) (p + q - 1) (by lia) hx.1), ?_⟩
    change (K₂.d (p + q - 1) (p + q - 1 + 1)).hom y ∈ F₂ ((p - r + 1) + (r - 1)) (p + q - 1 + 1)
    have hdy : (K₂.d (p + q - 1) (p + q)).hom y =
        ((f.f (p + q)).hom x - (g.f (p + q)).hom x) - z := by rw [hxy]; abel
    exact d_mem_transport K₂ F₂ (by lia) (by lia)
      (hdy ▸ sub_mem (sub_mem (hf p (p + q) ⟨x, hx.1, rfl⟩) (hg p (p + q) ⟨x, hx.1, rfl⟩)) hz_p)
  have hz_cocycle : z ∈ approxCocycleIn K₂ F₂ (r - 1) (p + 1) (p + q) := by
    refine ⟨hz_p1, ?_⟩
    change (K₂.d (p + q) (p + q + 1)).hom z ∈ F₂ ((p + 1) + (r - 1)) (p + q + 1)
    have hdz : (K₂.d (p + q) (p + q + 1)).hom z =
        (f.f (p + q + 1)).hom ((K₁.d (p + q) (p + q + 1)).hom x) -
          (g.f (p + q + 1)).hom ((K₁.d (p + q) (p + q + 1)).hom x) := by
      rw [show z = ((f.f (p + q)).hom x - (g.f (p + q)).hom x) -
        (K₂.d (p + q - 1) (p + q)).hom y by rw [hxy]; abel,
        map_sub, map_sub, K₂.d_comp_d_apply, sub_zero, hom_d_apply, hom_d_apply]
    rw [show (p + 1) + (r - 1) = p + r by lia, hdz]
    exact sub_mem (hf (p + r) (p + q + 1) ⟨_, hx.2, rfl⟩) (hg (p + r) (p + q + 1) ⟨_, hx.2, rfl⟩)
  rw [hxy]
  exact add_mem (Submodule.mem_sup_left hz_cocycle) (Submodule.mem_sup_right ⟨y, hy_cocycle, rfl⟩)

/-- Shift-`-1` filtered cochain homotopy invariance: if `f, g : K₁ ⟶ K₂` preserve filtrations and
are connected by a cochain homotopy `H` mapping `F₁^p` into `F₂^{p - 1}`, then
`E_r(f) = E_r(g)` for all `2 ≤ r`. -/
theorem cochainSpectralPageMap_eq_of_filteredHomotopy (f g : K₁ ⟶ K₂)
    (hf : ∀ p n : ℤ, (F₁ p n).map (f.f n).hom ≤ F₂ p n)
    (hg : ∀ p n : ℤ, (F₁ p n).map (g.f n).hom ≤ F₂ p n)
    (H : ∀ n m : ℤ, m + 1 = n → K₁.X n →ₗ[R] K₂.X m)
    (hH : ∀ (n : ℤ) (x : K₁.X n), (f.f n).hom x - (g.f n).hom x =
      (K₂.d (n - 1) n).hom (H n (n - 1) (by lia) x) +
        H (n + 1) n (by lia) ((K₁.d n (n + 1)).hom x))
    (hHF : ∀ (p n m : ℤ) (hnm : m + 1 = n) {x : K₁.X n}, x ∈ F₁ p n → H n m hnm x ∈ F₂ (p - 1) m)
    {r : ℤ} (hr : 2 ≤ r) (p q : ℤ) :
    cochainSpectralPageMap F₁ F₂ f hf r p q = cochainSpectralPageMap F₁ F₂ g hg r p q :=
  cochainSpectralPageMap_eq_of_filteredHomotopyShift F₁ F₂ f g hf hg 1 H hH hHF hr p q

/-- Categorical `Homotopy` form of shift-`-1` filtered homotopy invariance for `2 ≤ r`. -/
theorem cochainSpectralPageMap_eq_of_homotopy {f g : K₁ ⟶ K₂}
    (hf : ∀ p n : ℤ, (F₁ p n).map (f.f n).hom ≤ F₂ p n)
    (hg : ∀ p n : ℤ, (F₁ p n).map (g.f n).hom ≤ F₂ p n) (h : Homotopy f g)
    (hHF : ∀ (p n m : ℤ), m + 1 = n → (F₁ p n).map (h.hom n m).hom ≤ F₂ (p - 1) m)
    {r : ℤ} (hr : 2 ≤ r) (p q : ℤ) :
    cochainSpectralPageMap F₁ F₂ f hf r p q = cochainSpectralPageMap F₁ F₂ g hg r p q := by
  refine cochainSpectralPageMap_eq_of_filteredHomotopy F₁ F₂ f g hf hg
    (fun n m _ ↦ (h.hom n m).hom) (fun n x ↦ ?_)
    (fun p n m hnm {_} hx ↦ hHF p n m hnm ⟨_, hx, rfl⟩) hr p q
  have hc := congr($(h.comm n).hom x)
  rw [dNext_eq h.hom (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
    prevD_eq h.hom (show (ComplexShape.up ℤ).Rel (n - 1) n by simp [ComplexShape.up_Rel])] at hc
  simp only [ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply,
    LinearMap.comp_apply] at hc
  rw [hc]; abel
end FilteredHomotopy

/-! ### 4. Filtered Deformation Retracts and Submodule Subcomplexes -/

section DeformationRetract
variable {R : Type u} [Ring R]

section RetractPair
variable {K₁ K₂ : CochainComplex (ModuleCat.{v} R) ℤ}
  (F₁ : ℤ → ∀ n : ℤ, Submodule R (K₁.X n)) (F₂ : ℤ → ∀ n : ℤ, Submodule R (K₂.X n))

/-- A filtration-preserving cochain deformation retraction `(ι : K₁ ⟶ K₂, ρ : K₂ ⟶ K₁)` with
`ρ ∘ ι = id` and a shift-`-1` filtered homotopy `H` between `id_{K₂}` and `ι ∘ ρ` induces an
`R`-linear equivalence `E_r^{p, q}(K₁, F₁) ≃ₗ[R] E_r^{p, q}(K₂, F₂)` for every `2 ≤ r`. -/
def cochainSpectralPageRetractEquiv [IsCochainFiltration K₂ F₂] (ι : K₁ ⟶ K₂) (ρ : K₂ ⟶ K₁)
    (hι : ∀ p n : ℤ, (F₁ p n).map (ι.f n).hom ≤ F₂ p n)
    (hρ : ∀ p n : ℤ, (F₂ p n).map (ρ.f n).hom ≤ F₁ p n)
    (hρ_ι : ∀ (n : ℤ) (x : K₁.X n), (ρ.f n).hom ((ι.f n).hom x) = x)
    (H : ∀ n m : ℤ, m + 1 = n → K₂.X n →ₗ[R] K₂.X m)
    (hH : ∀ (n : ℤ) (x : K₂.X n), x - (ι.f n).hom ((ρ.f n).hom x) =
      (K₂.d (n - 1) n).hom (H n (n - 1) (by lia) x) +
        H (n + 1) n (by lia) ((K₂.d n (n + 1)).hom x))
    (hHF : ∀ (p n m : ℤ) (hnm : m + 1 = n) {x : K₂.X n}, x ∈ F₂ p n → H n m hnm x ∈ F₂ (p - 1) m)
    {r : ℤ} (hr : 2 ≤ r) (p q : ℤ) :
    cochainSpectralPage K₁ F₁ r p q ≃ₗ[R] cochainSpectralPage K₂ F₂ r p q :=
  LinearEquiv.ofLinearMap (cochainSpectralPageMap F₁ F₂ ι hι r p q)
    (cochainSpectralPageMap F₂ F₁ ρ hρ r p q)
    (by
      have heq := cochainSpectralPageMap_eq_of_filteredHomotopy F₂ F₂ (𝟙 K₂) (ρ ≫ ι)
        (fun _ _ ↦ by simp)
        (fun p' n' ↦ by rintro _ ⟨x, hx, rfl⟩; exact hι p' n' ⟨_, hρ p' n' ⟨x, hx, rfl⟩, rfl⟩)
        H (fun n x ↦ by simpa using hH n x) hHF hr p q
      rw [cochainSpectralPageMap_comp, ← heq, cochainSpectralPageMap_id])
    (by
      rw [cochainSpectralPageMap_comp]
      have hcomp : ι ≫ ρ = 𝟙 K₁ := HomologicalComplex.hom_ext _ _ fun n ↦
        ModuleCat.hom_ext <| LinearMap.ext (hρ_ι n)
      refine (cochainSpectralPageMap_congr_hom F₁ F₁ (ι ≫ ρ) (𝟙 K₁) _
        (fun _ _ ↦ by simp) r p q fun x _ ↦ by simp [hcomp]).trans ?_
      exact cochainSpectralPageMap_id F₁ _ r p q)

section RetractAPI
variable [IsCochainFiltration K₂ F₂] (ι : K₁ ⟶ K₂) (ρ : K₂ ⟶ K₁)
  (hι : ∀ p n : ℤ, (F₁ p n).map (ι.f n).hom ≤ F₂ p n)
  (hρ : ∀ p n : ℤ, (F₂ p n).map (ρ.f n).hom ≤ F₁ p n)
  (hρ_ι : ∀ (n : ℤ) (x : K₁.X n), (ρ.f n).hom ((ι.f n).hom x) = x)
  (H : ∀ n m : ℤ, m + 1 = n → K₂.X n →ₗ[R] K₂.X m)
  (hH : ∀ (n : ℤ) (x : K₂.X n), x - (ι.f n).hom ((ρ.f n).hom x) =
    (K₂.d (n - 1) n).hom (H n (n - 1) (by lia) x) +
      H (n + 1) n (by lia) ((K₂.d n (n + 1)).hom x))
  (hHF : ∀ (p n m : ℤ) (hnm : m + 1 = n) {x : K₂.X n}, x ∈ F₂ p n → H n m hnm x ∈ F₂ (p - 1) m)

@[simp] theorem cochainSpectralPageRetractEquiv_apply {r : ℤ} (hr : 2 ≤ r) (p q : ℤ)
    (z : cochainSpectralPage K₁ F₁ r p q) :
    cochainSpectralPageRetractEquiv F₁ F₂ ι ρ hι hρ hρ_ι H hH hHF hr p q z =
      cochainSpectralPageMap F₁ F₂ ι hι r p q z := rfl

@[simp] theorem cochainSpectralPageRetractEquiv_symm_apply {r : ℤ} (hr : 2 ≤ r) (p q : ℤ)
    (z : cochainSpectralPage K₂ F₂ r p q) :
    (cochainSpectralPageRetractEquiv F₁ F₂ ι ρ hι hρ hρ_ι H hH hHF hr p q).symm z =
      cochainSpectralPageMap F₂ F₁ ρ hρ r p q z := rfl

/-- Compatibility of `cochainSpectralPageRetractEquiv` with the spectral differential `d_r`. -/
theorem cochainSpectralPageDiff_cochainSpectralPageRetractEquiv {r : ℤ} (hr : 2 ≤ r) (p q : ℤ)
    (z : cochainSpectralPage K₁ F₁ r p q) :
    cochainSpectralPageDiff K₂ F₂ r p q
        (cochainSpectralPageRetractEquiv F₁ F₂ ι ρ hι hρ hρ_ι H hH hHF hr p q z) =
      cochainSpectralPageRetractEquiv F₁ F₂ ι ρ hι hρ hρ_ι H hH hHF hr (p + r) (q - r + 1)
        (cochainSpectralPageDiff K₁ F₁ r p q z) :=
  cochainSpectralPageDiff_cochainSpectralPageMap F₁ F₂ ι hι r p q z
end RetractAPI
end RetractPair

/-- Cochain subcomplex cut out by a degreewise differential-stable submodule family `A`. -/
@[simps X] def submoduleCochainComplex (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (A : ∀ n : ℤ, Submodule R (K.X n))
    (hAd : ∀ (n m : ℤ) {x : K.X n}, x ∈ A n → (K.d n m).hom x ∈ A m) :
    CochainComplex (ModuleCat.{v} R) ℤ where
  X n := ModuleCat.of R (A n)
  d n m := ModuleCat.ofHom <| (K.d n m).hom.restrict fun _ hx ↦ hAd n m hx
  shape _ _ h := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subtype.ext (by simp [K.shape _ _ h])
  d_comp_d' n m k _ _ := ModuleCat.hom_ext <| LinearMap.ext fun ⟨x, _⟩ ↦
    Subtype.ext (K.d_comp_d_apply n m k x)

/-- Canonical inclusion cochain morphism `submoduleCochainComplex K A hAd ⟶ K`. -/
@[simps f] def submoduleCochainComplexι (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (A : ∀ n : ℤ, Submodule R (K.X n))
    (hAd : ∀ (n m : ℤ) {x : K.X n}, x ∈ A n → (K.d n m).hom x ∈ A m) :
    submoduleCochainComplex K A hAd ⟶ K where
  f n := ModuleCat.ofHom (A n).subtype
  comm' _ _ _ := by ext; rfl

/-- Restricted decreasing filtration `(F^p K^n) ∩ A^n` on `submoduleCochainComplex K A hAd`. -/
def restrictedCochainFiltration (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (K.X n)) (A : ∀ n : ℤ, Submodule R (K.X n))
    (hAd : ∀ (n m : ℤ) {x : K.X n}, x ∈ A n → (K.d n m).hom x ∈ A m) (p n : ℤ) :
    Submodule R ((submoduleCochainComplex K A hAd).X n) := (F p n).comap (A n).subtype

@[simp, grind =] theorem mem_restrictedCochainFiltration_iff
    (K : CochainComplex (ModuleCat.{v} R) ℤ) (F : ℤ → ∀ n : ℤ, Submodule R (K.X n))
    (A : ∀ n : ℤ, Submodule R (K.X n))
    (hAd : ∀ (n m : ℤ) {x : K.X n}, x ∈ A n → (K.d n m).hom x ∈ A m) (p n : ℤ)
    (x : (submoduleCochainComplex K A hAd).X n) :
    x ∈ restrictedCochainFiltration K F A hAd p n ↔ x.1 ∈ F p n := Iff.rfl

/-- `restrictedCochainFiltration` is a cochain filtration whenever `F` is. -/
instance instIsCochainFiltrationRestricted (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (K.X n)) [IsCochainFiltration K F]
    (A : ∀ n : ℤ, Submodule R (K.X n))
    (hAd : ∀ (n m : ℤ) {x : K.X n}, x ∈ A n → (K.d n m).hom x ∈ A m) :
    IsCochainFiltration (submoduleCochainComplex K A hAd)
      (restrictedCochainFiltration K F A hAd) where
  anti {_ _} hp n _ hx := IsCochainFiltration.anti (K := K) (F := F) hp n hx
  d_mem p n m _ hx := IsCochainFiltration.d_mem (K := K) (F := F) p n m hx

/-- Cochain retraction `K ⟶ submoduleCochainComplex K A hAd` assembled from degreewise linear
projections commuting with the differential. -/
@[simps f] def submoduleCochainRetraction (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (A : ∀ n : ℤ, Submodule R (K.X n))
    (hAd : ∀ (n m : ℤ) {x : K.X n}, x ∈ A n → (K.d n m).hom x ∈ A m)
    (ρ : ∀ n : ℤ, K.X n →ₗ[R] K.X n) (hρA : ∀ (n : ℤ) (x : K.X n), ρ n x ∈ A n)
    (hρ_d : ∀ (n m : ℤ) (x : K.X n), (K.d n m).hom (ρ n x) = ρ m ((K.d n m).hom x)) :
    K ⟶ submoduleCochainComplex K A hAd where
  f n := ModuleCat.ofHom <| (ρ n).codRestrict (A n) (hρA n)
  comm' n m _ := ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext (hρ_d n m x)

/-- Submodule deformation-retract specialization: if `A` is a `d`-stable submodule subcomplex of
`K` with a filtration-preserving cochain projection `ρ` onto `A` and a shift-`-1` homotopy `H`
satisfying `x - ρ x = d (H x) + H (d x)`, then the inclusion of `A` induces an `R`-linear
isomorphism `E_r^{p, q}(A, F|_A) ≃ₗ[R] E_r^{p, q}(K, F)` for every `2 ≤ r`. -/
def cochainSpectralPageSubmoduleRetractEquiv (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (K.X n)) [IsCochainFiltration K F]
    (A : ∀ n : ℤ, Submodule R (K.X n))
    (hAd : ∀ (n m : ℤ) {x : K.X n}, x ∈ A n → (K.d n m).hom x ∈ A m)
    (ρ : ∀ n : ℤ, K.X n →ₗ[R] K.X n) (hρA : ∀ (n : ℤ) (x : K.X n), ρ n x ∈ A n)
    (hρ_id : ∀ (n : ℤ) {x : K.X n}, x ∈ A n → ρ n x = x)
    (hρ_d : ∀ (n m : ℤ) (x : K.X n), (K.d n m).hom (ρ n x) = ρ m ((K.d n m).hom x))
    (hρF : ∀ (p n : ℤ) {x : K.X n}, x ∈ F p n → ρ n x ∈ F p n)
    (H : ∀ n m : ℤ, m + 1 = n → K.X n →ₗ[R] K.X m)
    (hH : ∀ (n : ℤ) (x : K.X n), x - ρ n x =
      (K.d (n - 1) n).hom (H n (n - 1) (by lia) x) +
        H (n + 1) n (by lia) ((K.d n (n + 1)).hom x))
    (hHF : ∀ (p n m : ℤ) (hnm : m + 1 = n) {x : K.X n}, x ∈ F p n → H n m hnm x ∈ F (p - 1) m)
    {r : ℤ} (hr : 2 ≤ r) (p q : ℤ) :
    cochainSpectralPage (submoduleCochainComplex K A hAd)
        (restrictedCochainFiltration K F A hAd) r p q ≃ₗ[R]
      cochainSpectralPage K F r p q :=
  cochainSpectralPageRetractEquiv (restrictedCochainFiltration K F A hAd) F
    (submoduleCochainComplexι K A hAd) (submoduleCochainRetraction K A hAd ρ hρA hρ_d)
    (by rintro p' n' _ ⟨⟨x, hxA⟩, hxF, rfl⟩; exact hxF)
    (by rintro p' n' _ ⟨x, hxF, rfl⟩; exact hρF p' n' hxF)
    (fun n ⟨x, hxA⟩ ↦ Subtype.ext (hρ_id n hxA)) H hH hHF hr p q

@[simp] theorem cochainSpectralPageSubmoduleRetractEquiv_apply
    (K : CochainComplex (ModuleCat.{v} R) ℤ) (F : ℤ → ∀ n : ℤ, Submodule R (K.X n))
    [IsCochainFiltration K F] (A : ∀ n : ℤ, Submodule R (K.X n))
    (hAd : ∀ (n m : ℤ) {x : K.X n}, x ∈ A n → (K.d n m).hom x ∈ A m)
    (ρ : ∀ n : ℤ, K.X n →ₗ[R] K.X n) (hρA : ∀ (n : ℤ) (x : K.X n), ρ n x ∈ A n)
    (hρ_id : ∀ (n : ℤ) {x : K.X n}, x ∈ A n → ρ n x = x)
    (hρ_d : ∀ (n m : ℤ) (x : K.X n), (K.d n m).hom (ρ n x) = ρ m ((K.d n m).hom x))
    (hρF : ∀ (p n : ℤ) {x : K.X n}, x ∈ F p n → ρ n x ∈ F p n)
    (H : ∀ n m : ℤ, m + 1 = n → K.X n →ₗ[R] K.X m)
    (hH : ∀ (n : ℤ) (x : K.X n), x - ρ n x =
      (K.d (n - 1) n).hom (H n (n - 1) (by lia) x) +
        H (n + 1) n (by lia) ((K.d n (n + 1)).hom x))
    (hHF : ∀ (p n m : ℤ) (hnm : m + 1 = n) {x : K.X n}, x ∈ F p n → H n m hnm x ∈ F (p - 1) m)
    {r : ℤ} (hr : 2 ≤ r) (p q : ℤ)
    (z : cochainSpectralPage (submoduleCochainComplex K A hAd)
      (restrictedCochainFiltration K F A hAd) r p q) :
    cochainSpectralPageSubmoduleRetractEquiv K F A hAd ρ hρA hρ_id hρ_d hρF H hH hHF hr p q z =
      cochainSpectralPageMap (restrictedCochainFiltration K F A hAd) F
        (submoduleCochainComplexι K A hAd)
        (by rintro p' n' _ ⟨⟨_, _⟩, hxF, rfl⟩; exact hxF) r p q z := rfl
end DeformationRetract

/-! ### 5. Base-Case Computations and Sharpness Witnesses -/

section SharpnessWitnesses
variable (R : Type u) [Ring R]

/-- Filtration-preserving cochain projection on `unitStepCochainComplex R` acting as the identity
in degrees `0` and `1` and vanishing in all other degrees. -/
@[simps f] def unitStepActiveProj : unitStepCochainComplex R ⟶ unitStepCochainComplex R where
  f n := if n = 0 ∨ n = 1 then 𝟙 ((unitStepCochainComplex R).X n) else 0
  comm' n m _ := by
    by_cases hnm : n = 0 ∧ m = 1
    · rcases hnm with ⟨rfl, rfl⟩; rfl
    · rw [show (unitStepCochainComplex R).d n m = 0 from
        ite_eq_right_iff.mpr fun h ↦ (hnm h).elim,
        CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.zero_comp]

/-- `unitStepActiveProj R` preserves `unitStepCochainFiltration R` in every filtration and
cohomological degree. -/
theorem unitStepActiveProj_filtration_le (p n : ℤ) :
    (unitStepCochainFiltration R p n).map ((unitStepActiveProj R).f n).hom ≤
      unitStepCochainFiltration R p n := by
  rintro _ ⟨x, hx, rfl⟩; rw [unitStepActiveProj_f]
  by_cases hn : n = 0 ∨ n = 1
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hn).elim]; simpa using hx
  · rw [ite_eq_right_iff.mpr fun h ↦ (hn h).elim]; simp

/-- Explicit degree-`-1` contracting homotopy for `unitStepActiveProj R` on
`unitStepCochainComplex R`, equal to `id_R` from degree `1` to degree `0` and `0` elsewhere. -/
def unitStepContractingHomotopy (n m : ℤ) (_ : m + 1 = n) :
    (unitStepCochainComplex R).X n →ₗ[R] (unitStepCochainComplex R).X m :=
  if n = 1 ∧ m = 0 then LinearMap.id else 0

/-- Cochain homotopy identity connecting `unitStepActiveProj R` and `0` on
`unitStepCochainComplex R`. -/
theorem unitStepContractingHomotopy_comm (n : ℤ) (x : (unitStepCochainComplex R).X n) :
    ((unitStepActiveProj R).f n).hom x -
        ((0 : unitStepCochainComplex R ⟶ unitStepCochainComplex R).f n).hom x =
      ((unitStepCochainComplex R).d (n - 1) n).hom
        (unitStepContractingHomotopy R n (n - 1) (by lia) x) +
      unitStepContractingHomotopy R (n + 1) n (by lia)
        (((unitStepCochainComplex R).d n (n + 1)).hom x) := by
  by_cases hn0 : n = 0
  · subst hn0; simp [unitStepContractingHomotopy]; rfl
  · by_cases hn1 : n = 1
    · subst hn1; simp [unitStepContractingHomotopy]; rfl
    · simp [hn0, hn1, unitStepContractingHomotopy]

/-- `unitStepContractingHomotopy R` shifts `unitStepCochainFiltration R` by `-1`. -/
theorem unitStepContractingHomotopy_mem (p n m : ℤ) (hnm : m + 1 = n)
    {x : (unitStepCochainComplex R).X n} (hx : x ∈ unitStepCochainFiltration R p n) :
    unitStepContractingHomotopy R n m hnm x ∈ unitStepCochainFiltration R (p - 1) m := by
  by_cases h10 : n = 1 ∧ m = 0
  · rcases h10 with ⟨rfl, rfl⟩
    by_cases hp : p ≤ 1
    · have hp' : p - 1 ≤ 0 := by lia
      change _ ∈ (if p - 1 ≤ 0 then ⊤ else _)
      rw [ite_eq_left_iff.mpr fun h ↦ (h hp').elim]; exact Submodule.mem_top
    · have hp0 : ¬ p ≤ 0 := by lia
      have hp1 : p ≠ 1 := by lia
      change x ∈ (if p ≤ 0 then ⊤ else if p = 1 then _ else ⊥) at hx
      rw [ite_eq_right_iff.mpr fun h ↦ (hp0 h).elim,
        ite_eq_right_iff.mpr fun h ↦ (hp1 h).elim, Submodule.mem_bot] at hx
      rw [hx, map_zero]; exact zero_mem _
  · simp [unitStepContractingHomotopy, h10]

/-- Unconditional verification for `2 ≤ r`: `unitStepActiveProj R` induces the zero map on every
spectral page `E_r^{p, q}` with `2 ≤ r`. -/
theorem cochainSpectralPageMap_unitStepActiveProj_eq_zero_of_two_le {r : ℤ} (hr : 2 ≤ r)
    (p q : ℤ) :
    cochainSpectralPageMap (unitStepCochainFiltration R) (unitStepCochainFiltration R)
      (unitStepActiveProj R) (unitStepActiveProj_filtration_le R) r p q = 0 := by
  rw [← cochainSpectralPageMap_zero (unitStepCochainFiltration R) (unitStepCochainFiltration R)
    (fun _ _ ↦ by simp) r p q]
  exact cochainSpectralPageMap_eq_of_filteredHomotopy (unitStepCochainFiltration R)
    (unitStepCochainFiltration R) (unitStepActiveProj R) 0
    (unitStepActiveProj_filtration_le R) (fun _ _ ↦ by simp)
    (unitStepContractingHomotopy R) (unitStepContractingHomotopy_comm R)
    (unitStepContractingHomotopy_mem R) hr p q

/-- Base-case application of `cochainSpectralPageHomologyEquiv`: on `unitStepCochainComplex R`,
the differential `d_1^{0, 0}` has trivial kernel. -/
theorem ker_cochainSpectralPageDiff_unitStep_one_eq_bot :
    LinearMap.ker (cochainSpectralPageDiff (unitStepCochainComplex R)
      (unitStepCochainFiltration R) 1 0 0) = ⊥ := by
  rw [eq_bot_iff]; rintro z hz
  have hin : cochainSpectralPageIncomingDiff (unitStepCochainComplex R)
      (unitStepCochainFiltration R) 1 0 0 = 0 := by
    refine LinearMap.ext fun w ↦ ?_
    obtain ⟨⟨x, hx⟩, rfl⟩ := cochainSpectralPageMk_surjective _ _ 1 (0 - 1) (0 + 1 - 1) w
    rw [cochainSpectralPageIncomingDiff_mk, LinearMap.zero_apply,
      cochainSpectralPageMk_eq_zero_iff]
    dsimp
    rw [show (unitStepCochainComplex R).d (-1) 0 = 0 from rfl, ModuleCat.hom_zero,
      LinearMap.zero_apply]
    exact zero_mem _
  have hsub := subsingleton_cochainSpectralPage_unitStep_two R
  have hq0 : (Submodule.Quotient.mk ⟨z, hz⟩ :
      LinearMap.ker (cochainSpectralPageDiff (unitStepCochainComplex R)
        (unitStepCochainFiltration R) 1 0 0) ⧸
      (LinearMap.range (cochainSpectralPageIncomingDiff (unitStepCochainComplex R)
        (unitStepCochainFiltration R) 1 0 0)).comap _) = 0 :=
    (cochainSpectralPageHomologyEquiv (unitStepCochainComplex R)
      (unitStepCochainFiltration R) 1 0 0).injective (hsub.elim _ _)
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, hin, LinearMap.range_zero,
    Submodule.mem_bot] at hq0
  exact hq0

/-- Sharpness of `2 ≤ r` in `cochainSpectralPageMap_eq_of_filteredHomotopy`: although
`unitStepActiveProj R` and `0` are connected by the shift-`-1` filtered cochain homotopy
`unitStepContractingHomotopy R`, their induced maps on `E_1^{0, 0}` are distinct whenever
`[Nontrivial R]`. -/
theorem cochainSpectralPageMap_unitStepActiveProj_one_ne_zero [Nontrivial R] :
    cochainSpectralPageMap (unitStepCochainFiltration R) (unitStepCochainFiltration R)
      (unitStepActiveProj R) (unitStepActiveProj_filtration_le R) 1 0 0 ≠
    cochainSpectralPageMap (unitStepCochainFiltration R) (unitStepCochainFiltration R)
      0 (fun _ _ ↦ by simp) 1 0 0 := by
  intro heq; rw [cochainSpectralPageMap_zero] at heq
  have hid : cochainSpectralPageMap (unitStepCochainFiltration R) (unitStepCochainFiltration R)
      (unitStepActiveProj R) (unitStepActiveProj_filtration_le R) 1 0 0 = LinearMap.id := by
    refine LinearMap.ext fun z ↦ ?_
    obtain ⟨⟨x, hx⟩, rfl⟩ := cochainSpectralPageMk_surjective _ _ 1 0 0 z
    rw [cochainSpectralPageMap_mk, LinearMap.id_apply]; congr 1
  rw [hid] at heq
  obtain ⟨a, b, hab⟩ := nontrivial_cochainSpectralPage_unitStep_one R
  exact hab (by
    have ha := congr($heq a); have hb := congr($heq b)
    simp only [LinearMap.id_apply, LinearMap.zero_apply] at ha hb; rw [ha, hb])
end SharpnessWitnesses

end CochainComplex
