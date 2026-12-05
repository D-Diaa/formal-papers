module
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Basic
/-!
# Approximate Cycles and Spectral Pages of Filtered Complexes
Submodule construction of the spectral sequence of a filtered chain or cochain complex of modules
over a unital ring `R`, with page-`1` identification, `H(E^r, d^r) ≃ₗ[R] E^{r+1}`,
`SpectralSequence` assembly, and first-quadrant strong convergence.

## Main declarations
- `ChainComplex`: `IsChainFiltration`, `isChainFiltration_iff`, `filtrationSubcomplex`,
  `filtrationSubcomplexι`, `filtrationSubcomplexMap`, `filtrationGradedComplex`,
  `homologyFiltration`, `approxCycle`, `approxDenom`, `approxDenom_le_approxCycle`, `spectralPage`,
  `spectralPageMk`, `spectralPageDiff`, `spectralPageDiff_comp_spectralPageDiff`,
  `spectralPageOneEquiv`, `filtrationTripleShortComplex`, `filtrationTripleShortComplex_shortExact`,
  `spectralPageOneEquiv_spectralPageDiff`, `spectralPageHomologyEquiv`,
  `chainFiltrationSpectralSequence`, `homologyFiltration_neg_one_eq_bot`,
  `homologyFiltration_self_eq_top`, `spectralPageEquivHomologyGraded`, `unitStepChainComplex`.
- `CochainComplex`: `IsCochainFiltration`, `isCochainFiltration_iff`, `cochainSubcomplex`,
  `cochainSubcomplexι`, `cochainSubcomplexMap`, `cohomologyFiltration`, `approxCocycle`,
  `approxCoboundaryDenom`, `approxCoboundaryDenom_le_approxCocycle`, `cochainSpectralPage`,
  `cochainSpectralPageMk`, `cochainSpectralPageDiff`,
  `cochainSpectralPageDiff_comp_cochainSpectralPageDiff`, `unitStepCochainComplex`.
-/
@[expose] public section
universe v u
open CategoryTheory
private lemma d_mem_transport {R : Type u} [Ring R] {c : ComplexShape ℤ}
    (C : HomologicalComplex (ModuleCat.{v} R) c) (F : ℤ → ∀ n : ℤ, Submodule R (C.X n))
    {n m m' p p' : ℤ} (hm : m = m') (hp : p = p') {x : C.X n}
    (hx : (C.d n m).hom x ∈ F p m) : (C.d n m').hom x ∈ F p' m' := by subst hm hp; exact hx

private lemma d_XIsoOfEq_hom_apply {R : Type u} [Ring R] {c : ComplexShape ℤ}
    (C : HomologicalComplex (ModuleCat.{v} R) c) {n n' : ℤ} (hn : n = n') (m : ℤ) (x : C.X n) :
    (C.d n' m).hom ((C.XIsoOfEq hn).hom.hom x) = (C.d n m).hom x := by subst hn; simp
/-! ### 1. Increasing Filtrations of Chain Complexes -/
namespace ChainComplex
section Filtration
variable {R : Type u} [Ring R]
/-- Increasing filtration `F_p C_n` of a chain complex `C` by differential-stable submodules. -/
class IsChainFiltration (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (C.X n)) : Prop where
  /-- Degreewise monotonicity. -/ mono : ∀ {p p' : ℤ}, p ≤ p' → ∀ n : ℤ, F p n ≤ F p' n
  /-- Differential stability. -/ d_mem (p n m : ℤ) {x : C.X n} : x ∈ F p n → (C.d n m).hom x ∈ F p m

/-- Characterization of `IsChainFiltration` as monotonicity and differential stability. -/
@[simp, grind =] theorem isChainFiltration_iff (C : ChainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (C.X n)) : IsChainFiltration C F ↔
      (∀ {p p' : ℤ}, p ≤ p' → ∀ n : ℤ, F p n ≤ F p' n) ∧
        ∀ (p n m : ℤ) {x : C.X n}, x ∈ F p n → (C.d n m).hom x ∈ F p m :=
  ⟨fun h ↦ ⟨h.mono, h.d_mem⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩
variable (C : ChainComplex (ModuleCat.{v} R) ℤ) (F : ℤ → ∀ n : ℤ, Submodule R (C.X n))
section Subcomplexes
variable [IsChainFiltration C F]
/-- Stage-`p` filtration subcomplex `F_p C_•` of an increasingly filtered chain complex. -/
@[simps X] def filtrationSubcomplex (p : ℤ) : ChainComplex (ModuleCat.{v} R) ℤ where
  X n := ModuleCat.of R (F p n)
  d n m := ModuleCat.ofHom <| (C.d n m).hom.restrict fun _ hx ↦ IsChainFiltration.d_mem p n m hx
  shape _ _ h := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subtype.ext (by simp [C.shape _ _ h])
  d_comp_d' n m k _ _ := ModuleCat.hom_ext <| LinearMap.ext fun ⟨x, _⟩ ↦
    Subtype.ext (C.d_comp_d_apply n m k x)

/-- Inclusion `F_p C_• ⟶ C_•`. -/
@[simps f] def filtrationSubcomplexι (p : ℤ) : filtrationSubcomplex C F p ⟶ C where
  f n := ModuleCat.ofHom (F p n).subtype; comm' _ _ _ := by ext; rfl

/-- `F_p C_• ⟶ C_•` is monic. -/
instance instMonoFiltrationSubcomplexι (p : ℤ) : Mono (filtrationSubcomplexι C F p) :=
  HomologicalComplex.mono_of_mono_f _ fun n ↦
    (ModuleCat.mono_iff_injective _).2 (F p n).injective_subtype

/-- Transition chain map `F_p C_• ⟶ F_{p'} C_•` for `p ≤ p'`. -/
@[simps f] def filtrationSubcomplexMap {p p' : ℤ} (hp : p ≤ p') :
    filtrationSubcomplex C F p ⟶ filtrationSubcomplex C F p' where
  f n := ModuleCat.ofHom <| Submodule.inclusion (IsChainFiltration.mono hp n)
  comm' _ _ _ := by ext; rfl

/-- `filtrationSubcomplexMap` is monic. -/
instance instMonoFiltrationSubcomplexMap {p p' : ℤ}
    (hp : p ≤ p') : Mono (filtrationSubcomplexMap C F hp) :=
  HomologicalComplex.mono_of_mono_f _ fun n ↦ (ModuleCat.mono_iff_injective _).2 <|
    Submodule.inclusion_injective (IsChainFiltration.mono hp n)

/-- Compatibility of the transition map `F_p C_• ⟶ F_{p'} C_•` with inclusion into `C_•`. -/
@[reassoc (attr := simp)] theorem filtrationSubcomplexMap_comp_ι {p p' : ℤ} (hp : p ≤ p') :
    filtrationSubcomplexMap C F hp ≫ filtrationSubcomplexι C F p' = filtrationSubcomplexι C F p :=
  by ext; rfl

/-- Quotient chain complex `F_p C_• / F_a C_•` for filtration levels `a` and `p`. -/
@[simps X] def filtrationStepComplex (p a : ℤ) : ChainComplex (ModuleCat.{v} R) ℤ where
  X n := ModuleCat.of R (F p n ⧸ (F a n).comap (F p n).subtype)
  d n m := ModuleCat.ofHom <| Submodule.mapQ _ _
    ((C.d n m).hom.restrict fun _ hx ↦ IsChainFiltration.d_mem p n m hx)
    fun ⟨_, _⟩ hx' ↦ IsChainFiltration.d_mem a n m hx'
  shape _ _ hnm := ModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
    obtain ⟨⟨_, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z; simp [C.shape _ _ hnm]
  d_comp_d' n m k _ _ := ModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
    obtain ⟨⟨x, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact (Submodule.Quotient.mk_eq_zero _).2 (by
      change (C.d m k).hom ((C.d n m).hom x) ∈ F a k; rw [C.d_comp_d_apply]; exact zero_mem _)

/-- Associated graded chain complex `F_p C_• / F_{p-1} C_•` at filtration degree `p`. -/
abbrev filtrationGradedComplex (p : ℤ) : ChainComplex (ModuleCat.{v} R) ℤ :=
  filtrationStepComplex C F p (p - 1)

/-- Induced filtration `F_p H_n(C) = im(H_n(F_p C) ⟶ H_n(C))` on homology. -/
noncomputable def homologyFiltration (p n : ℤ) : Submodule R (C.homology n) :=
  LinearMap.range (HomologicalComplex.homologyMap (filtrationSubcomplexι C F p) n).hom

/-- Definitional unfolding of `homologyFiltration`. -/
theorem homologyFiltration_def (p n : ℤ) : homologyFiltration C F p n =
    LinearMap.range (HomologicalComplex.homologyMap (filtrationSubcomplexι C F p) n).hom := rfl

/-- Monotonicity of the induced homology filtration `F_p H_n(C) ≤ F_{p'} H_n(C)` for `p ≤ p'`. -/
theorem homologyFiltration_mono {p p' : ℤ} (hp : p ≤ p') (n : ℤ) :
    homologyFiltration C F p n ≤ homologyFiltration C F p' n := by
  rintro _ ⟨w, rfl⟩; exact ⟨(HomologicalComplex.homologyMap (filtrationSubcomplexMap C F hp) n).hom
    w, by rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.homologyMap_comp,
      filtrationSubcomplexMap_comp_ι]⟩
end Subcomplexes
/-! ### 2. Approximate Cycles, Pages, and Differentials -/
/-- Approximate cycle submodule `Z^r_{p, q} = {x ∈ F_p C_{p+q} | ∂ x ∈ F_{p-r} C_{p+q-1}}`. -/
def approxCycle (r p q : ℤ) : Submodule R (C.X (p + q)) :=
  F p (p + q) ⊓ (F (p - r) (p + q - 1)).comap (C.d (p + q) (p + q - 1)).hom

/-- Definitional unfolding of `approxCycle`. -/
theorem approxCycle_def (r p q : ℤ) : approxCycle C F r p q =
    F p (p + q) ⊓ (F (p - r) (p + q - 1)).comap (C.d (p + q) (p + q - 1)).hom := rfl

/-- Membership criterion for the `r`-approximate cycle submodule `Z^r_{p, q}`. -/
@[simp, grind =] theorem mem_approxCycle_iff {r p q : ℤ} {x : C.X (p + q)} :
    x ∈ approxCycle C F r p q ↔
      x ∈ F p (p + q) ∧ (C.d (p + q) (p + q - 1)).hom x ∈ F (p - r) (p + q - 1) := Iff.rfl

/-- Denominator submodule `Z^{r-1}_{p-1, q+1} + ∂ Z^{r-1}_{p+r-1, q-r+2} ⊆ C_{p+q}`. -/
def approxDenom (r p q : ℤ) : Submodule R (C.X (p + q)) :=
  (approxCycle C F (r - 1) (p - 1) (q + 1)).map (C.XIsoOfEq (by lia)).hom.hom ⊔
    (approxCycle C F (r - 1) (p + r - 1) (q - r + 2)).map (C.d _ (p + q)).hom

/-- Definitional unfolding of `approxDenom`. -/
theorem approxDenom_def (r p q : ℤ) : approxDenom C F r p q =
    (approxCycle C F (r - 1) (p - 1) (q + 1)).map (C.XIsoOfEq (by lia)).hom.hom ⊔
      (approxCycle C F (r - 1) (p + r - 1) (q - r + 2)).map (C.d _ (p + q)).hom := rfl

private def approxCycleIn (r p n : ℤ) : Submodule R (C.X n) :=
  F p n ⊓ (F (p - r) (n - 1)).comap (C.d n (n - 1)).hom

private def approxDenomIn (r p n : ℤ) : Submodule R (C.X n) :=
  approxCycleIn C F (r - 1) (p - 1) n ⊔
    (approxCycleIn C F (r - 1) (p + r - 1) (n + 1)).map (C.d (n + 1) n).hom

private lemma approxCycle_map_XIsoOfEq (r p q n : ℤ) (h : p + q = n) :
    (approxCycle C F r p q).map (C.XIsoOfEq h).hom.hom = approxCycleIn C F r p n := by
  subst h; simp [approxCycle, approxCycleIn]

private lemma approxDenom_eq_approxDenomIn (r p q : ℤ) :
    approxDenom C F r p q = approxDenomIn C F r p (p + q) := by
  rw [approxDenom, approxDenomIn, approxCycle_map_XIsoOfEq]; congr 1
  rw [← approxCycle_map_XIsoOfEq C F (r - 1) (p + r - 1) (q - r + 2) (p + q + 1) (by lia),
    ← Submodule.map_comp, ← ModuleCat.hom_comp, HomologicalComplex.XIsoOfEq_hom_comp_d]

private lemma approxDenom_map_XIsoOfEq (r p q n : ℤ) (h : p + q = n) :
    (approxDenom C F r p q).map (C.XIsoOfEq h).hom.hom = approxDenomIn C F r p n := by
  subst h; simp [approxDenom_eq_approxDenomIn]

private lemma XIsoOfEq_inv_mem_approxCycle {r p q n : ℤ} (h : p + q = n) {x : C.X n}
    (hx : x ∈ approxCycleIn C F r p n) : (C.XIsoOfEq h).inv.hom x ∈ approxCycle C F r p q := by
  subst h; simpa [approxCycle, approxCycleIn] using hx

private lemma XIsoOfEq_hom_mem_approxCycleIn {r r' p p' n n' : ℤ} (hr : r = r') (hp : p = p')
    (hn : n = n') {x : C.X n} (hx : x ∈ approxCycleIn C F r p n) :
    (C.XIsoOfEq hn).hom.hom x ∈ approxCycleIn C F r' p' n' := by subst hr hp hn; simpa using hx

private lemma XIsoOfEq_hom_d_XIsoOfEq_inv {n n' m m' : ℤ} (hn : n = n') (hm : m = m') (x : C.X n') :
    (C.XIsoOfEq hm).hom.hom ((C.d n m).hom ((C.XIsoOfEq hn).inv.hom x)) = (C.d n' m').hom x := by
  subst hn hm; simp

private lemma XIsoOfEq_hom_d_eq {n n' m m' : ℤ} (hn : n = n') (hm : m = m') (x : C.X n) :
    (C.XIsoOfEq hm).hom.hom ((C.d n m).hom x) = (C.d n' m').hom ((C.XIsoOfEq hn).hom.hom x) := by
  subst hn hm; simp

private lemma approxCycle_congr {r r' p p' q q' : ℤ} (hr : r = r') (hp : p = p') (hq : q = q') :
    (approxCycle C F r p q).map (C.XIsoOfEq (by subst hp hq; rfl : p + q = p' + q')).hom.hom =
      approxCycle C F r' p' q' := by subst hr hp hq; simp

/-- The differential `∂` maps `Z^r_{p, q}` into `Z^r_{p - r, q + r - 1}`. -/
theorem d_mem_approxCycle (r p q : ℤ) {x : C.X (p + q)} (hx : x ∈ approxCycle C F r p q) :
    (C.d (p + q) ((p - r) + (q + r - 1))).hom x ∈ approxCycle C F r (p - r) (q + r - 1) := by
  rw [mem_approxCycle_iff]
  exact ⟨d_mem_transport C F (by lia) rfl hx.2, by rw [C.d_comp_d_apply]; exact zero_mem _⟩

/-- The differential `∂` maps `approxDenom C F r p q` into
`approxDenom C F r (p - r) (q + r - 1)`. -/
theorem d_mem_approxDenom (r p q : ℤ) {x : C.X (p + q)} (hx : x ∈ approxDenom C F r p q) :
    (C.d (p + q) ((p - r) + (q + r - 1))).hom x ∈ approxDenom C F r (p - r) (q + r - 1) := by
  rcases Submodule.mem_sup.1 hx with ⟨_, ⟨y, hy, rfl⟩, _, ⟨_, _, rfl⟩, rfl⟩
  rw [map_add, C.d_comp_d_apply, add_zero, d_XIsoOfEq_hom_apply]; refine Submodule.mem_sup_right ?_
  rw [← approxCycle_congr C F rfl (by lia : p - 1 = (p - r) + r - 1)
    (by lia : q + 1 = (q + r - 1) - r + 2)]
  exact ⟨(C.XIsoOfEq _).hom.hom y, ⟨y, hy, rfl⟩, d_XIsoOfEq_hom_apply C _ _ y⟩

/-- The `r`-th spectral page `E^r_{p, q}`. -/
def spectralPage (r p q : ℤ) : Type v :=
  approxCycle C F r p q ⧸ (approxDenom C F r p q).comap (approxCycle C F r p q).subtype

/-- Definitional unfolding of `spectralPage`. -/
theorem spectralPage_def (r p q : ℤ) : spectralPage C F r p q =
    (approxCycle C F r p q ⧸ (approxDenom C F r p q).comap (approxCycle C F r p q).subtype) := rfl

/-- Additive group on `E^r_{p, q}`. -/
instance instAddCommGroupSpectralPage (r p q : ℤ) :
    AddCommGroup (spectralPage C F r p q) := Submodule.Quotient.addCommGroup _

/-- `R`-module on `E^r_{p, q}`. -/
instance instModuleSpectralPage (r p q : ℤ) :
    Module R (spectralPage C F r p q) := Submodule.Quotient.module _

/-- Quotient map `Z^r_{p, q} →ₗ[R] E^r_{p, q}`. -/
def spectralPageMk (r p q : ℤ) :
    approxCycle C F r p q →ₗ[R] spectralPage C F r p q := Submodule.mkQ _

/-- Surjectivity of the quotient projection `Z^r_{p, q} →ₗ[R] E^r_{p, q}`. -/
theorem spectralPageMk_surjective (r p q : ℤ) : Function.Surjective (spectralPageMk C F r p q) :=
  Submodule.Quotient.mk_surjective _

/-- An approximate cycle vanishes in `E^r_{p, q}` iff it lies in `approxDenom C F r p q`. -/
@[simp, grind =] theorem spectralPageMk_eq_zero_iff {r p q : ℤ} {x : approxCycle C F r p q} :
    spectralPageMk C F r p q x = 0 ↔ x.1 ∈ approxDenom C F r p q := Submodule.Quotient.mk_eq_zero _

/-- Two approximate cycles represent the same class in `E^r_{p, q}` iff their difference lies in
`approxDenom C F r p q`. -/
theorem spectralPageMk_eq_iff {r p q : ℤ} {x y : approxCycle C F r p q} :
    spectralPageMk C F r p q x = spectralPageMk C F r p q y ↔ x.1 - y.1 ∈ approxDenom C F r p q :=
  Submodule.Quotient.eq _

/-- Linear equivalence between `spectralPage`s along index equalities. -/
def spectralPageCongr {r r' p p' q q' : ℤ} (hr : r = r') (hp : p = p') (hq : q = q') :
    spectralPage C F r p q ≃ₗ[R] spectralPage C F r' p' q' := by
  subst hr hp hq; exact LinearEquiv.refl R _

/-- Action of `spectralPageCongr` on quotient representatives. -/
@[simp] theorem spectralPageCongr_mk {r r' p p' q q' : ℤ} (hr : r = r') (hp : p = p')
    (hq : q = q') (x : approxCycle C F r p q) :
    spectralPageCongr C F hr hp hq (spectralPageMk C F r p q x) = spectralPageMk C F r' p' q'
      ⟨(C.XIsoOfEq (by subst hp hq; rfl)).hom.hom x.1, by subst hr hp hq; simp [x.2]⟩ := by
  subst hr hp hq; rfl

/-- Spectral differential `d^r_{p, q}` induced by `∂`. -/
def spectralPageDiff (r p q : ℤ) :
    spectralPage C F r p q →ₗ[R] spectralPage C F r (p - r) (q + r - 1) :=
  Submodule.mapQ _ _ (((C.d _ _).hom.comp (approxCycle C F r p q).subtype).codRestrict _
    fun ⟨_, hx⟩ ↦ d_mem_approxCycle C F r p q hx) fun ⟨_, _⟩ hxD ↦ d_mem_approxDenom C F r p q hxD

/-- Definitional unfolding of `spectralPageDiff`. -/
theorem spectralPageDiff_def (r p q : ℤ) : spectralPageDiff C F r p q =
    Submodule.mapQ _ _ (((C.d _ _).hom.comp (approxCycle C F r p q).subtype).codRestrict _
      fun ⟨_, hx⟩ ↦ d_mem_approxCycle C F r p q hx)
      fun ⟨_, _⟩ hxD ↦ d_mem_approxDenom C F r p q hxD := rfl

/-- Action of `spectralPageDiff` on a quotient representative `[x]`. -/
@[simp, grind =] theorem spectralPageDiff_mk (r p q : ℤ) (x : approxCycle C F r p q) :
    spectralPageDiff C F r p q (spectralPageMk C F r p q x) = spectralPageMk C F r (p - r)
      (q + r - 1) ⟨(C.d _ _).hom x.1, d_mem_approxCycle C F r p q x.2⟩ := rfl

/-- Square-zero law `d^r ∘ d^r = 0` for the chain spectral page differential. -/
@[simp] theorem spectralPageDiff_comp_spectralPageDiff (r p q : ℤ) :
    (spectralPageDiff C F r (p - r) (q + r - 1)).comp (spectralPageDiff C F r p q) = 0 := by
  ext ⟨x, hx⟩; refine (spectralPageMk_eq_zero_iff C F).2 ?_
  change (C.d _ _).hom ((C.d _ _).hom x) ∈ _; rw [C.d_comp_d_apply]; exact zero_mem _

/-- Incoming differential `d^r_{p+r, q-r+1}`. -/
def spectralPageIncomingDiff (r p q : ℤ) :
    spectralPage C F r (p + r) (q - r + 1) →ₗ[R] spectralPage C F r p q :=
  (spectralPageCongr C F rfl (by lia) (by lia)).toLinearMap.comp
    (spectralPageDiff C F r (p + r) (q - r + 1))

/-- Composition of the outgoing and incoming page-`r` differentials vanishes. -/
@[simp] theorem spectralPageDiff_comp_spectralPageIncomingDiff (r p q : ℤ) :
    (spectralPageDiff C F r p q).comp (spectralPageIncomingDiff C F r p q) = 0 := by
  ext ⟨x, hx⟩; change spectralPageDiff _ _ _ _ _ (spectralPageCongr C F _ _ _
    (spectralPageDiff _ _ _ _ _ (spectralPageMk C F r _ _ ⟨x, hx⟩))) = 0
  simp [d_XIsoOfEq_hom_apply, C.d_comp_d_apply]
section ApproxFiltrationLemmas
variable [IsChainFiltration C F]
/-- At page `r = 0`, the approximate cycle submodule `Z^0_{p, q}` equals `F_p C_{p+q}`. -/
@[simp] theorem approxCycle_zero (p q : ℤ) : approxCycle C F 0 p q = F p (p + q) := by
  ext x; simp only [mem_approxCycle_iff, sub_zero, and_iff_left_iff_imp]
  exact fun hx ↦ IsChainFiltration.d_mem p (p + q) (p + q - 1) hx

/-- Antitonicity of `Z^r_{p, q}` in `r`: `Z^{r'}_{p, q} ≤ Z^r_{p, q}` for `r ≤ r'`. -/
theorem approxCycle_antitone_r {r r' : ℤ} (hrr' : r ≤ r') (p q : ℤ) :
    approxCycle C F r' p q ≤ approxCycle C F r p q :=
  fun _ hx ↦ ⟨hx.1, IsChainFiltration.mono (by lia) _ hx.2⟩

/-- Monotonicity of `Z^r_{p, q}` in the filtration index `p` along fixed total degree `p + q`. -/
theorem approxCycle_mono_p {p p' q q' : ℤ} (r : ℤ) (hpp' : p ≤ p') (hpq : p + q = p' + q') :
    (approxCycle C F r p q).map (C.XIsoOfEq hpq).hom.hom ≤ approxCycle C F r p' q' := by
  rw [approxCycle_map_XIsoOfEq C F r p q (p' + q') hpq]
  exact fun _ hx ↦ ⟨IsChainFiltration.mono hpp' _ hx.1, IsChainFiltration.mono (by lia) _ hx.2⟩

/-- Inclusion `approxDenom C F r p q ≤ approxCycle C F r p q`. -/
theorem approxDenom_le_approxCycle (r p q : ℤ) : approxDenom C F r p q ≤ approxCycle C F r p q := by
  rw [approxDenom_eq_approxDenomIn]
  refine sup_le (fun _ hx ↦ ⟨IsChainFiltration.mono (by lia) _ hx.1,
    d_mem_transport C F rfl (by lia) hx.2⟩) ?_
  rintro _ ⟨y, ⟨_, hy₂⟩, rfl⟩; rw [mem_approxCycle_iff]
  exact ⟨d_mem_transport C F (by lia) (by lia) hy₂, by rw [C.d_comp_d_apply]; exact zero_mem _⟩
end ApproxFiltrationLemmas
/-! ### 3. Page-`1` and Page-Homology Isomorphisms -/
section PageOneAndHomology
variable [IsChainFiltration C F]
/-- Quotient map `Z^1_{p, q} →ₗ F_p / F_{p-1}`. -/
def approxCycleOneToGraded (p q : ℤ) :
    approxCycle C F 1 p q →ₗ[R] (filtrationGradedComplex C F p).X (p + q) :=
  ((F (p - 1) (p + q)).comap (F p (p + q)).subtype).mkQ.comp (Submodule.inclusion fun _ h ↦ h.1)

/-- Every `1`-approximate cycle maps to a cycle in the graded complex `F_p / F_{p-1}`. -/
theorem d_approxCycleOneToGraded (p q : ℤ) (z : approxCycle C F 1 p q) :
    ((filtrationGradedComplex C F p).d (p + q) (p + q - 1)).hom
      (approxCycleOneToGraded C F p q z) = 0 := (Submodule.Quotient.mk_eq_zero _).2 z.2.2

/-- Class map `Z^1_{p, q} →ₗ H(F_p/F_{p-1})`. -/
noncomputable def approxCycleOneToGradedHomology (p q : ℤ) :
    approxCycle C F 1 p q →ₗ[R] (filtrationGradedComplex C F p).homology (p + q) :=
  (filtrationGradedComplex C F p).moduleCatHomologyClass (ChainComplex.next ℤ (p + q))
    (approxCycleOneToGraded C F p q) (d_approxCycleOneToGraded C F p q)

private lemma approxDenomIn_one_eq (p n : ℤ) :
    approxDenomIn C F 1 p n = F (p - 1) n ⊔ (F p (n + 1)).map (C.d (n + 1) n).hom := by
  rw [approxDenomIn]; congr 1
  · ext x; simp only [approxCycleIn, sub_self, sub_zero, Submodule.mem_inf, Submodule.mem_comap]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, IsChainFiltration.d_mem (p - 1) n (n - 1) hx⟩⟩
  · congr 1; ext x; simp only [approxCycleIn, sub_self, add_sub_cancel_right, sub_zero,
      Submodule.mem_inf, Submodule.mem_comap]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, IsChainFiltration.d_mem p (n + 1) (n + 1 - 1) hx⟩⟩

/-- Surjectivity of the class map `Z^1_{p, q} →ₗ[R] H_{p+q}(F_p / F_{p-1})`. -/
theorem approxCycleOneToGradedHomology_surjective (p q : ℤ) :
    Function.Surjective (approxCycleOneToGradedHomology C F p q) := by
  refine (filtrationGradedComplex C F p).moduleCatHomologyClass_surjective _ _ _ fun z hz ↦ ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have hz' : Submodule.Quotient.mk (p := (F (p - 1) (p + q - 1)).comap (F p (p + q - 1)).subtype)
      ⟨(C.d (p + q) (p + q - 1)).hom x, IsChainFiltration.d_mem p _ _ hx⟩ = 0 := hz
  exact ⟨⟨x, hx, (Submodule.Quotient.mk_eq_zero
    ((F (p - 1) (p + q - 1)).comap (F p (p + q - 1)).subtype)).1 hz'⟩, rfl⟩

/-- The kernel of `approxCycleOneToGradedHomology` is the page-`1` denominator submodule. -/
theorem ker_approxCycleOneToGradedHomology (p q : ℤ) :
    LinearMap.ker (approxCycleOneToGradedHomology C F p q) =
      (approxDenom C F 1 p q).comap (approxCycle C F 1 p q).subtype := by
  ext ⟨x, hx⟩; rw [LinearMap.mem_ker, approxCycleOneToGradedHomology,
    (filtrationGradedComplex C F p).moduleCatHomologyClass_eq_zero_iff _ _ _
      (ChainComplex.prev ℤ (p + q)),
    Submodule.mem_comap, Submodule.coe_subtype, approxDenom_eq_approxDenomIn, approxDenomIn_one_eq]
  change (∃ w, _) ↔ x ∈ F (p - 1) (p + q) ⊔ (F p (p + q + 1)).map (C.d (p + q + 1) (p + q)).hom
  refine ⟨?_, fun hxD ↦ ?_⟩
  · rintro ⟨w, hw⟩; obtain ⟨⟨u, hu⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
    have hw' : Submodule.Quotient.mk (p := (F (p - 1) (p + q)).comap (F p (p + q)).subtype)
        ⟨(C.d (p + q + 1) (p + q)).hom u, IsChainFiltration.d_mem p _ _ hu⟩ =
      Submodule.Quotient.mk ⟨x, hx.1⟩ := hw
    have hdiff := (Submodule.Quotient.eq ((F (p - 1) (p + q)).comap (F p (p + q)).subtype)).1 hw'
    rw [show x = (x - (C.d (p + q + 1) (p + q)).hom u) + (C.d (p + q + 1) (p + q)).hom u by abel]
    exact add_mem (Submodule.mem_sup_left (by simpa [neg_sub] using neg_mem hdiff))
      (Submodule.mem_sup_right ⟨u, hu, rfl⟩)
  · rcases Submodule.mem_sup.1 hxD with ⟨y, hy, _, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨Submodule.Quotient.mk ⟨u, hu⟩, (Submodule.Quotient.eq _).2 ?_⟩
    change (C.d _ _).hom u - (y + (C.d _ _).hom u) ∈ F _ _
    simpa [sub_add_eq_sub_sub] using neg_mem hy

/-- Isomorphism `E^1_{p, q} ≃ₗ[R] H_{p+q}(F_p / F_{p-1})`. -/
noncomputable def spectralPageOneEquiv (p q : ℤ) :
    spectralPage C F 1 p q ≃ₗ[R] (filtrationGradedComplex C F p).homology (p + q) :=
  (Submodule.quotEquivOfEq _ _ (ker_approxCycleOneToGradedHomology C F p q)).symm.trans
    ((approxCycleOneToGradedHomology C F p q).quotKerEquivOfSurjective
      (approxCycleOneToGradedHomology_surjective C F p q))

/-- Action of `spectralPageOneEquiv` on quotient representatives `[x]`. -/
@[simp] theorem spectralPageOneEquiv_mk (p q : ℤ) (x : approxCycle C F 1 p q) :
    spectralPageOneEquiv C F p q (spectralPageMk C F 1 p q x) =
      approxCycleOneToGradedHomology C F p q x := rfl

/-- Short exact sequence `0 ⟶ F_{p-1}/F_{p-2} ⟶ F_p/F_{p-2} ⟶ F_p/F_{p-1} ⟶ 0`. -/
def filtrationTripleShortComplex (p : ℤ) : ShortComplex (ChainComplex (ModuleCat.{v} R) ℤ) where
  X₁ := filtrationGradedComplex C F (p - 1); X₂ := filtrationStepComplex C F p (p - 2)
  X₃ := filtrationGradedComplex C F p
  f :=
    { f n := ModuleCat.ofHom <| Submodule.mapQ _ _
        (Submodule.inclusion (IsChainFiltration.mono (by lia) n))
        fun ⟨_, _⟩ hx ↦ by simpa [show p - 1 - 1 = p - 2 by lia] using hx
      comm' _ _ _ := by ext z; obtain ⟨⟨_, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z; rfl }
  g :=
    { f n := ModuleCat.ofHom <| Submodule.mapQ _ _ LinearMap.id
        fun ⟨_, _⟩ hx ↦ IsChainFiltration.mono (by lia) n hx
      comm' _ _ _ := by ext z; obtain ⟨⟨_, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z; rfl }
  zero := HomologicalComplex.hom_ext _ _ fun _ ↦ ModuleCat.hom_ext <| LinearMap.ext fun z ↦ by
    obtain ⟨⟨_, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact (Submodule.Quotient.mk_eq_zero _).2 hx

/-- Short exactness of `F_{p-1}/F_{p-2} ⟶ F_p/F_{p-2} ⟶ F_p/F_{p-1}`. -/
theorem filtrationTripleShortComplex_shortExact (p : ℤ) :
    (filtrationTripleShortComplex C F p).ShortExact := by
  rw [HomologicalComplex.shortExact_iff_degreewise_shortExact]; intro n
  refine ModuleCat.shortComplex_shortExact _ (fun z ↦ ?_) (fun z₁ z₂ hz ↦ ?_) fun z ↦ ?_
  · obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    refine ⟨fun hz ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
    · have hz' : Submodule.Quotient.mk (p := (F (p - 1) n).comap (F p n).subtype) ⟨x, hx⟩ = 0 := hz
      exact ⟨Submodule.Quotient.mk
        ⟨x, (Submodule.Quotient.mk_eq_zero ((F (p - 1) n).comap (F p n).subtype)).1 hz'⟩, rfl⟩
    · obtain ⟨⟨_, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      rw [← hw]; exact (Submodule.Quotient.mk_eq_zero _).2 hy
  · obtain ⟨⟨x₁, hx₁⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z₁
    obtain ⟨⟨x₂, hx₂⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z₂
    have hz' : Submodule.Quotient.mk (p := (F (p - 2) n).comap (F p n).subtype)
        ⟨x₁, IsChainFiltration.mono (by lia) n hx₁⟩ =
        Submodule.Quotient.mk ⟨x₂, IsChainFiltration.mono (by lia) n hx₂⟩ := hz
    exact (Submodule.Quotient.eq _).2 (by simpa [show p - 1 - 1 = p - 2 by lia] using
      (Submodule.Quotient.eq ((F (p - 2) n).comap (F p n).subtype)).1 hz')
  · obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, rfl⟩

/-- Under `spectralPageOneEquiv`, `d^1` equals the connecting map `δ` of the filtration triple. -/
theorem spectralPageOneEquiv_spectralPageDiff (p q : ℤ) (z : spectralPage C F 1 p q) :
    spectralPageOneEquiv C F (p - 1) (q + 1 - 1) (spectralPageDiff C F 1 p q z) =
      ((filtrationTripleShortComplex_shortExact C F p).δ (p + q) ((p - 1) + (q + 1 - 1))
        (by simp only [ComplexShape.down_Rel]; lia)).hom (spectralPageOneEquiv C F p q z) := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  change spectralPageOneEquiv _ _ _ _ (spectralPageDiff _ _ 1 p q (spectralPageMk C F 1 p q _)) =
    ((filtrationTripleShortComplex_shortExact C F p).δ _ _ _).hom
      (spectralPageOneEquiv C F p q (spectralPageMk C F 1 p q ⟨x, hx⟩))
  rw [spectralPageDiff_mk, spectralPageOneEquiv_mk, spectralPageOneEquiv_mk]; symm
  dsimp [approxCycleOneToGradedHomology]; rw [HomologicalComplex.moduleCatHomologyClass_apply,
    HomologicalComplex.moduleCatHomologyClass_apply]
  refine (filtrationTripleShortComplex_shortExact C F p).moduleCat_δ_homologyπ
    (p + q) ((p - 1) + (q + 1 - 1)) (by simp only [ComplexShape.down_Rel]; lia)
    ((filtrationGradedComplex C F p).moduleCatCyclesMk (approxCycleOneToGraded C F p q ⟨x, hx⟩)
      (p + q - 1) (ChainComplex.next ℤ (p + q)) (d_approxCycleOneToGraded C F p q ⟨x, hx⟩))
    (Submodule.Quotient.mk (p := (F (p - 2) (p + q)).comap (F p (p + q)).subtype) ⟨x, hx.1⟩) ?_
    ((filtrationGradedComplex C F (p - 1)).moduleCatCyclesMk
      (approxCycleOneToGraded C F (p - 1) (q + 1 - 1)
        ⟨(C.d (p + q) ((p - 1) + (q + 1 - 1))).hom x, d_mem_approxCycle C F 1 p q hx⟩)
      ((p - 1) + (q + 1 - 1) - 1) (ChainComplex.next ℤ ((p - 1) + (q + 1 - 1)))
      (d_approxCycleOneToGraded C F (p - 1) (q + 1 - 1) _)) ?_
  · change _ = ((filtrationGradedComplex C F p).iCycles (p + q)).hom _
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk]; rfl
  · change ((filtrationTripleShortComplex C F p).f.f _).hom
      (((filtrationGradedComplex C F (p - 1)).iCycles _).hom _) = _
    rw [HomologicalComplex.iCycles_moduleCatCyclesMk]; rfl

/-- Inclusion `Z^{r+1}_{p, q} →ₗ ker d^r`. -/
def approxCycleSuccToKerDiff (r p q : ℤ) :
    approxCycle C F (r + 1) p q →ₗ[R] LinearMap.ker (spectralPageDiff C F r p q) :=
  ((spectralPageMk C F r p q).comp (Submodule.inclusion
    (approxCycle_antitone_r C F (by lia) p q))).codRestrict _ fun ⟨x, hx⟩ ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.inclusion_apply, spectralPageDiff_mk,
        spectralPageMk_eq_zero_iff, approxDenom_eq_approxDenomIn]
      refine Submodule.mem_sup_left ⟨d_mem_transport C F (by lia) (by lia) hx.2, ?_⟩
      change (C.d _ _).hom ((C.d _ _).hom x) ∈ F _ _; rw [C.d_comp_d_apply]; exact zero_mem _

/-- Surjectivity of the quotient map `Z^{r+1}_{p, q} →ₗ[R] ker(d^r) / im(d^r)`. -/
theorem approxCycleSuccToPageHomology_surjective (r p q : ℤ) :
    Function.Surjective (Submodule.mkQ
      ((LinearMap.range (spectralPageIncomingDiff C F r p q)).comap
        (LinearMap.ker (spectralPageDiff C F r p q)).subtype) ∘ₗ
      approxCycleSuccToKerDiff C F r p q) := by
  rintro w; obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have hz' : spectralPageDiff C F r p q (spectralPageMk C F r p q ⟨x, hx⟩) = 0 := hz
  rw [spectralPageDiff_mk, spectralPageMk_eq_zero_iff, approxDenom_eq_approxDenomIn] at hz'
  rcases Submodule.mem_sup.1 hz' with ⟨u, hu, _, ⟨y, hy, rfl⟩, hdu⟩; dsimp at hdu
  have hy_deg : ((p - r) + (q + r - 1)) + 1 = p + q := by lia
  let y' : C.X (p + q) := (C.XIsoOfEq hy_deg).hom.hom y
  have hy'_mem := XIsoOfEq_hom_mem_approxCycleIn C F rfl (by lia : (p - r) + r - 1 = p - 1)
    hy_deg hy
  have hx_sub : x - y' ∈ approxCycle C F (r + 1) p q :=
    ⟨sub_mem hx.1 (IsChainFiltration.mono (by lia) _ hy'_mem.1),
      d_mem_transport C F (by lia) (by lia) ((by
        rw [map_sub, d_XIsoOfEq_hom_apply, ← hdu, add_sub_cancel_right] :
          (C.d (p + q) ((p - r) + (q + r - 1))).hom (x - y') = u) ▸ hu.1)⟩
  refine ⟨⟨x - y', hx_sub⟩, congrArg Submodule.Quotient.mk (Subtype.ext ?_)⟩
  change spectralPageMk C F r p q ⟨x - y', _⟩ = spectralPageMk C F r p q ⟨x, hx⟩
  rw [spectralPageMk_eq_iff]; change (x - y') - x ∈ approxDenom C F r p q
  rw [sub_sub_cancel_left, approxDenom_eq_approxDenomIn]
  exact neg_mem (Submodule.mem_sup_left hy'_mem)

/-- The kernel of `Z^{r+1}_{p, q} →ₗ[R] ker(d^r) / im(d^r)` is `approxDenom C F (r + 1) p q`. -/
theorem ker_approxCycleSuccToPageHomology (r p q : ℤ) :
    LinearMap.ker (Submodule.mkQ
      ((LinearMap.range (spectralPageIncomingDiff C F r p q)).comap
        (LinearMap.ker (spectralPageDiff C F r p q)).subtype) ∘ₗ
      approxCycleSuccToKerDiff C F r p q) =
      (approxDenom C F (r + 1) p q).comap (approxCycle C F (r + 1) p q).subtype := by
  ext ⟨x, hx⟩
  rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_comap, Submodule.coe_subtype]
  have hx_r : x ∈ approxCycle C F r p q := approxCycle_antitone_r C F (by lia) p q hx
  change spectralPageMk C F r p q ⟨x, hx_r⟩ ∈ LinearMap.range (spectralPageIncomingDiff C F r p q) ↔
    x ∈ approxDenom C F (r + 1) p q
  rw [approxDenom_eq_approxDenomIn]; refine ⟨?_, fun hxD ↦ ?_⟩
  · rintro ⟨z, hz⟩; obtain ⟨⟨w, hw⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    change spectralPageCongr C F _ _ _ (spectralPageDiff C F r (p + r) (q - r + 1)
      (spectralPageMk C F r (p + r) (q - r + 1) ⟨w, hw⟩)) = _ at hz
    rw [spectralPageDiff_mk, spectralPageCongr_mk, spectralPageMk_eq_iff,
      approxDenom_eq_approxDenomIn] at hz
    rcases Submodule.mem_sup.1 hz with ⟨u, hu, _, ⟨v, hv, rfl⟩, huv⟩
    let w' : C.X (p + q + 1) := (C.XIsoOfEq (by lia : (p + r) + (q - r + 1) = p + q + 1)).hom.hom w
    have hw'_mem : w' ∈ approxCycleIn C F r (p + r) (p + q + 1) := by
      rw [← approxCycle_map_XIsoOfEq C F r (p + r) (q - r + 1) _ (by lia)]; exact ⟨w, hw, rfl⟩
    dsimp at huv; rw [XIsoOfEq_hom_d_eq C (by lia : (p + r) + (q - r + 1) = p + q + 1) _ w] at huv
    have hv_mem : v ∈ approxCycleIn C F r (p + r) (p + q + 1) :=
      ⟨IsChainFiltration.mono (by lia) _ hv.1, d_mem_transport C F rfl (by lia) hv.2⟩
    have hx_eq : x = -u + (C.d (p + q + 1) (p + q)).hom (w' - v) := by rw [map_sub]; grind
    have hu_mem : -u ∈ approxCycleIn C F r (p - 1) (p + q) := ⟨neg_mem hu.1, by
      change (C.d (p + q) (p + q - 1)).hom (-u) ∈ F (p - 1 - r) (p + q - 1)
      rw [show (C.d (p + q) (p + q - 1)).hom (-u) = (C.d (p + q) (p + q - 1)).hom x by
        rw [hx_eq, map_add, C.d_comp_d_apply, add_zero]]
      exact d_mem_transport C F rfl (by lia) hx.2⟩
    rw [hx_eq, approxDenomIn]
    exact add_mem (Submodule.mem_sup_left (by simpa [show r + 1 - 1 = r by lia] using hu_mem))
      (Submodule.mem_sup_right ⟨w' - v, by
        simpa [show r + 1 - 1 = r by lia, show p + (r + 1) - 1 = p + r by lia] using
          sub_mem hw'_mem hv_mem, rfl⟩)
  · rw [approxDenomIn] at hxD; rcases Submodule.mem_sup.1 hxD with ⟨u, hu, _, ⟨w, hw, rfl⟩, hsum⟩
    have hw_deg : (p + r) + (q - r + 1) = p + q + 1 := by lia
    have hw₀ := XIsoOfEq_inv_mem_approxCycle C F hw_deg
      (by simpa [show r + 1 - 1 = r by lia, show p + (r + 1) - 1 = p + r by lia] using hw)
    refine ⟨spectralPageMk C F r (p + r) (q - r + 1) ⟨(C.XIsoOfEq hw_deg).inv.hom w, hw₀⟩, ?_⟩
    change spectralPageCongr C F _ _ _ (spectralPageDiff C F r (p + r) (q - r + 1)
      (spectralPageMk C F r (p + r) (q - r + 1) ⟨_, hw₀⟩)) = spectralPageMk C F r p q ⟨x, hx_r⟩
    rw [spectralPageDiff_mk, spectralPageCongr_mk, spectralPageMk_eq_iff,
      approxDenom_eq_approxDenomIn]; dsimp
    rw [XIsoOfEq_hom_d_XIsoOfEq_inv C hw_deg (by lia), ← hsum,
      show (C.d (p + q + 1) (p + q)).hom w - (u + (C.d (p + q + 1) (p + q)).hom w) = -u by abel]
    have hu' : u ∈ approxCycleIn C F r (p - 1) (p + q) := by
      simpa [show r + 1 - 1 = r by lia] using hu
    exact neg_mem (Submodule.mem_sup_left ⟨hu'.1, IsChainFiltration.mono (by lia) _ hu'.2⟩)

/-- Canonical isomorphism `ker d^r / im d^r ≃ₗ[R] E^{r+1}_{p, q}`. -/
noncomputable def spectralPageHomologyEquiv (r p q : ℤ) :
    (LinearMap.ker (spectralPageDiff C F r p q) ⧸
        (LinearMap.range (spectralPageIncomingDiff C F r p q)).comap
          (LinearMap.ker (spectralPageDiff C F r p q)).subtype) ≃ₗ[R]
      spectralPage C F (r + 1) p q :=
  ((Submodule.mkQ _ ∘ₗ approxCycleSuccToKerDiff C F r p q).quotKerEquivOfSurjective
      (approxCycleSuccToPageHomology_surjective C F r p q)).symm.trans
    (Submodule.quotEquivOfEq _ _ (ker_approxCycleSuccToPageHomology C F r p q))

/-- Action of `(spectralPageHomologyEquiv C F r p q).symm` on quotient representatives `[x]`. -/
@[simp] theorem spectralPageHomologyEquiv_symm_mk (r p q : ℤ)
    (x : approxCycle C F (r + 1) p q) :
    (spectralPageHomologyEquiv C F r p q).symm (spectralPageMk C F (r + 1) p q x) =
      Submodule.Quotient.mk (approxCycleSuccToKerDiff C F r p q x) := rfl
end PageOneAndHomology
/-- Bigraded family `pq ↦ E^r_{pq}`. -/
abbrev pageComplexObj (r : ℤ) (pq : ℤ × ℤ) : ModuleCat.{v} R :=
  ModuleCat.of R (spectralPage C F r pq.1 pq.2)

/-- Shift differential on `pageComplexObj`. -/
abbrev pageComplexDiffSelf (r : ℤ) (pq : ℤ × ℤ) :
    pageComplexObj C F r pq ⟶ pageComplexObj C F r (pq + (-r, r - 1)) :=
  ModuleCat.ofHom <| (spectralPageCongr C F rfl (by dsimp; lia) (by dsimp; lia)).toLinearMap.comp
    (spectralPageDiff C F r pq.1 pq.2)

/-- Page `(E^r, d^r)` as a `HomologicalComplex` of shape `ComplexShape.up' (-r, r - 1)`. -/
@[simps X, implicit_reducible] def chainSpectralPageComplex (r : ℤ) :
    HomologicalComplex (ModuleCat.{v} R) (ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) where
  X := pageComplexObj C F r
  d pq pq' := if h : pq + (-r, r - 1) = pq' then
      pageComplexDiffSelf C F r pq ≫ eqToHom (congrArg (pageComplexObj C F r) h) else 0
  shape _ _ hpq := dite_eq_right_of_eq_false (eq_false hpq)
  d_comp_d' pq _ _ h₁₂ h₂₃ := by
    dsimp [ComplexShape.up'] at h₁₂ h₂₃; subst h₁₂ h₂₃
    rw [dite_eq_left_of_eq_true (eq_true rfl), dite_eq_left_of_eq_true (eq_true rfl),
      eqToHom_refl, Category.comp_id, eqToHom_refl, Category.comp_id]
    refine ModuleCat.hom_ext <| LinearMap.ext fun z ↦ ?_
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    change spectralPageCongr C F _ _ _ (spectralPageDiff C F r _ _ (spectralPageCongr C F _ _ _
      (spectralPageDiff C F r pq.1 pq.2 (spectralPageMk C F r pq.1 pq.2 ⟨x, hx⟩)))) = 0
    rw [spectralPageDiff_mk, spectralPageCongr_mk, spectralPageDiff_mk, spectralPageCongr_mk,
      spectralPageMk_eq_zero_iff]; dsimp
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, HomologicalComplex.d_comp_XIsoOfEq_hom,
      d_XIsoOfEq_hom_apply, C.d_comp_d_apply]; exact zero_mem _

private lemma pageComplex_d_hom (r : ℤ) {pq pq' : ℤ × ℤ} (h : pq + (-r, r - 1) = pq') :
    ((chainSpectralPageComplex C F r).d pq pq').hom =
      (spectralPageCongr C F rfl (by have h₁ := congrArg Prod.fst h; dsimp at h₁; lia)
        (by have h₂ := congrArg Prod.snd h; dsimp at h₂; lia)).toLinearMap.comp
        (spectralPageDiff C F r pq.1 pq.2) := by
  have hd : (chainSpectralPageComplex C F r).d pq pq' =
      pageComplexDiffSelf C F r pq ≫ eqToHom (congrArg (pageComplexObj C F r) h) :=
    dite_eq_left_of_eq_true (eq_true h)
  rw [hd]; subst h; rw [eqToHom_refl, Category.comp_id]; rfl

/-- The outgoing differential of `chainSpectralPageComplex C F r` at `(p, q)` is
`spectralPageDiff C F r p q`. -/
theorem chainSpectralPageComplex_d_out (r p q : ℤ) :
    ((chainSpectralPageComplex C F r).d (p, q) (p - r, q + r - 1)).hom =
      spectralPageDiff C F r p q := by
  rw [pageComplex_d_hom C F r (by ext <;> dsimp <;> lia)]; ext z; simp [spectralPageCongr]

/-- The incoming differential of `chainSpectralPageComplex C F r` at `(p, q)` is
`spectralPageIncomingDiff C F r p q`. -/
theorem chainSpectralPageComplex_d_in (r p q : ℤ) :
    ((chainSpectralPageComplex C F r).d (p + r, q - r + 1) (p, q)).hom =
      spectralPageIncomingDiff C F r p q :=
  pageComplex_d_hom C F r (by ext <;> dsimp <;> lia)

/-- Identification of `(chainSpectralPageComplex C F r).homology` with `ker(d^r) / im(d^r)`. -/
noncomputable def chainSpectralPageHomologyIso (r p q : ℤ) :
    (chainSpectralPageComplex C F r).homology (p, q) ≅
      ModuleCat.of R (LinearMap.ker (spectralPageDiff C F r p q) ⧸
        (LinearMap.range (spectralPageIncomingDiff C F r p q)).comap
          (LinearMap.ker (spectralPageDiff C F r p q)).subtype) := by
  let K := chainSpectralPageComplex C F r
  let S := K.sc' (p + r, q - r + 1) (p, q) (p - r, q + r - 1)
  have hd_out : S.g.hom = spectralPageDiff C F r p q := chainSpectralPageComplex_d_out C F r p q
  have hd_in : S.f.hom = spectralPageIncomingDiff C F r p q :=
    chainSpectralPageComplex_d_in C F r p q
  refine ShortComplex.homologyMapIso (K.isoSc' _ _ _
    ((ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).prev_eq' (by ext <;> dsimp <;> lia))
    ((ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)).next_eq' (by ext <;> dsimp <;> lia))) ≪≫
    S.moduleCatHomologyIso ≪≫ (Submodule.Quotient.equiv _ _
      (LinearEquiv.ofEq _ _ (congrArg LinearMap.ker hd_out)) ?_).toModuleIso
  ext ⟨y, _⟩; refine ⟨fun hmem ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
  · rcases Submodule.mem_map.1 hmem with ⟨⟨_, _⟩, ⟨w, hw⟩, hy_eq⟩
    exact ⟨w, hd_in ▸ (congrArg Subtype.val hw).trans (congrArg Subtype.val hy_eq)⟩
  · refine Submodule.mem_map.2 ⟨⟨S.f.hom w, S.moduleCat_zero_apply w⟩, ⟨w, rfl⟩, ?_⟩
    apply Subtype.ext; change S.f.hom w = y; rwa [hd_in]
/-! ### 4. Spectral Sequence Assembly and First-Quadrant Strong Convergence -/
section Convergence
variable [IsChainFiltration C F]
/-- Spectral pages `(E^r, d^r)` assembled into a `CategoryTheory.SpectralSequence` from `r = 1`. -/
@[simps page] noncomputable def chainFiltrationSpectralSequence : SpectralSequence (ModuleCat.{v} R)
      (fun r ↦ ComplexShape.up' (⟨-r, r - 1⟩ : ℤ × ℤ)) 1 where
  page r _ := chainSpectralPageComplex C F r
  iso r _ pq hrr' _ := chainSpectralPageHomologyIso C F r pq.1 pq.2 ≪≫
    ((spectralPageHomologyEquiv C F r pq.1 pq.2).trans
      (spectralPageCongr C F hrr' rfl rfl)).toModuleIso

private lemma filtration_eq_bot_of_neg (hbot : ∀ n : ℤ, F (-1) n = ⊥) {p : ℤ} (hp : p < 0)
    (n : ℤ) : F p n = ⊥ :=
  eq_bot_iff.2 ((IsChainFiltration.mono (by lia : p ≤ -1) n).trans (hbot n).le)

/-- A homology class lies in `F_p H_n(C)` iff it is represented by a cycle in `F_p C_n`. -/
theorem mem_homologyFiltration_iff (p n : ℤ) (z : C.homology n) :
    z ∈ homologyFiltration C F p n ↔ ∃ (x : C.X n) (hdx : (C.d n (n - 1)).hom x = 0),
      x ∈ F p n ∧ C.moduleCatKerHomologyClass (ChainComplex.next ℤ n) ⟨x, hdx⟩ = z := by
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨x, hdx, hx, hcl⟩ ↦ ?_⟩
  · obtain ⟨⟨y, hy⟩, rfl⟩ := (filtrationSubcomplex C F p).moduleCatKerHomologyClass_surjective
      (ChainComplex.next ℤ n) w
    exact ⟨y.1, congrArg Subtype.val hy, y.2,
      ((filtrationSubcomplex C F p).homologyMap_moduleCatKerHomologyClass
        (ChainComplex.next ℤ n) (filtrationSubcomplexι C F p) ⟨y, hy⟩).symm.trans hw⟩
  · rw [← hcl]; have hdx' : ((filtrationSubcomplex C F p).d n (n - 1)).hom ⟨x, hx⟩ = 0 :=
      Subtype.ext hdx
    exact ⟨(filtrationSubcomplex C F p).moduleCatKerHomologyClass (ChainComplex.next ℤ n)
      ⟨⟨x, hx⟩, hdx'⟩, (filtrationSubcomplex C F p).homologyMap_moduleCatKerHomologyClass
        (ChainComplex.next ℤ n) (filtrationSubcomplexι C F p) ⟨⟨x, hx⟩, hdx'⟩⟩

/-- If `F_{-1} C_n = ⊥` in every degree, then `F_{-1} H_n(C) = ⊥`. -/
theorem homologyFiltration_neg_one_eq_bot (hbot : ∀ n : ℤ, F (-1) n = ⊥) (n : ℤ) :
    homologyFiltration C F (-1) n = ⊥ := eq_bot_iff.2 fun z hz ↦ by
  obtain ⟨x, hdx, hx, rfl⟩ := (mem_homologyFiltration_iff C F (-1) n z).1 hz
  rw [hbot n, Submodule.mem_bot] at hx
  simp [show (⟨x, hdx⟩ : LinearMap.ker (C.d n (n - 1)).hom) = 0 from Subtype.ext hx]

private lemma step_down_of_subsingleton_page_one
    (hq : ∀ p q : ℤ, q < 0 → Subsingleton (spectralPage C F 1 p q)) {s m : ℤ} (hms : m < s)
    {x : C.X m} (hx : x ∈ F s m) (hdx : (C.d m (m - 1)).hom x ∈ F (s - 1) (m - 1)) :
    ∃ y ∈ F (s - 1) m, ∃ u ∈ F s (m + 1), x = y + (C.d (m + 1) m).hom u := by
  have hdeg : s + (m - s) = m := by lia
  have hx₀ := XIsoOfEq_inv_mem_approxCycle C F hdeg ⟨hx, by simpa using hdx⟩
  have hmk0 : spectralPageMk C F 1 s (m - s) ⟨(C.XIsoOfEq hdeg).inv.hom x, hx₀⟩ = 0 :=
    (hq s (m - s) (by lia)).elim _ _
  have hxD : x ∈ approxDenomIn C F 1 s m := by
    rw [← approxDenom_map_XIsoOfEq C F 1 s (m - s) m hdeg]
    refine ⟨_, (spectralPageMk_eq_zero_iff C F).1 hmk0, ?_⟩
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id, ModuleCat.hom_id,
      LinearMap.id_apply]
  rw [approxDenomIn_one_eq] at hxD
  rcases Submodule.mem_sup.1 hxD with ⟨y, hy, _, ⟨u, hu, rfl⟩, h⟩; exact ⟨y, hy, u, hu, h.symm⟩

private lemma descend_filtration_of_subsingleton_page_one
    (hq : ∀ p q : ℤ, q < 0 → Subsingleton (spectralPage C F 1 p q)) {b m a : ℤ} (hbm : m ≤ b)
    (ha : a ≤ b) : ∀ {k : ℕ} {x : C.X m}, x ∈ F (b + k) m → (C.d m (m - 1)).hom x ∈ F a (m - 1) →
      ∃ y ∈ F b m, ∃ u : C.X (m + 1), x = y + (C.d (m + 1) m).hom u
  | 0, x, hx, _ => ⟨x, by simpa using hx, 0, by simp⟩
  | k + 1, x, hx, hdx => by
    obtain ⟨y₁, hy₁, u₁, _, rfl⟩ := step_down_of_subsingleton_page_one C F hq
      (by lia : m < b + (k + 1 : ℕ)) hx (IsChainFiltration.mono (by lia) _ hdx)
    obtain ⟨y, hy, u₂, rfl⟩ := descend_filtration_of_subsingleton_page_one hq hbm ha
      (IsChainFiltration.mono (by lia : b + (k + 1 : ℕ) - 1 ≤ b + k) _ hy₁)
      (by simpa [map_add, C.d_comp_d_apply] using hdx)
    exact ⟨y, hy, u₂ + u₁, by rw [map_add, add_assoc]⟩

/-- For an exhaustive filtration with `E^1_{p, q} = 0` for `q < 0`, `F_n H_n(C) = ⊤` for `n ≥ 0`. -/
theorem homologyFiltration_self_eq_top (hexh : ∀ (n : ℤ) (x : C.X n), ∃ p : ℕ, x ∈ F p n)
    (hq : ∀ p q : ℤ, q < 0 → Subsingleton (spectralPage C F 1 p q)) {n : ℤ} (hn : 0 ≤ n) :
    homologyFiltration C F n n = ⊤ := by
  rw [eq_top_iff]; intro z _; obtain ⟨⟨x, hdx⟩, rfl⟩ :=
    C.moduleCatKerHomologyClass_surjective (ChainComplex.next ℤ n) z
  obtain ⟨s, hs⟩ := hexh n x
  obtain ⟨y, hy, u, hxu⟩ := descend_filtration_of_subsingleton_page_one C F hq (le_refl n)
    (le_refl n) (IsChainFiltration.mono (by lia) n hs : x ∈ F (n + s) n)
    (by rw [LinearMap.mem_ker.1 hdx]; exact zero_mem _)
  have hdy : (C.d n (n - 1)).hom y = 0 := by
    have hdx0 : (C.d n (n - 1)).hom x = 0 := hdx
    rw [hxu, map_add, C.d_comp_d_apply, add_zero] at hdx0; exact hdx0
  rw [mem_homologyFiltration_iff]; refine ⟨y, hdy, hy, ?_⟩; rw [← sub_eq_zero, ← map_sub]
  refine (C.exact_inclusion_moduleCatKerHomologyClass (ChainComplex.next ℤ n)
    (ChainComplex.prev ℤ n) _).2 ⟨⟨-(C.d (n + 1) n).hom u, -u, map_neg _ _⟩, Subtype.ext ?_⟩
  change -(C.d (n + 1) n).hom u = y - x; rw [hxu]; abel

/-- When `F_{-1} C = ⊥` and `p < r`, every element of `Z^r_{p, q}` is an exact cycle in `C`. -/
theorem d_eq_zero_of_mem_approxCycle_of_lt (hbot : ∀ n : ℤ, F (-1) n = ⊥) {r p q : ℤ}
    (hpr : p < r) {x : C.X (p + q)} (hx : x ∈ approxCycle C F r p q) :
    (C.d (p + q) (p + q - 1)).hom x = 0 := by
  simpa [filtration_eq_bot_of_neg C F hbot (by lia : p - r < 0)] using hx.2

/-- Canonical map `Z^r_{p, q} →ₗ[R] F_p H_{p+q}(C) / F_{p-1} H_{p+q}(C)` for `max p (q + 1) < r`. -/
noncomputable def approxCycleToHomologyGraded (hbot : ∀ n : ℤ, F (-1) n = ⊥) {r p q : ℤ}
    (hr : max p (q + 1) < r) : approxCycle C F r p q →ₗ[R] homologyFiltration C F p (p + q) ⧸
      (homologyFiltration C F (p - 1) (p + q)).comap (homologyFiltration C F p (p + q)).subtype :=
  Submodule.mkQ _ ∘ₗ (((C.moduleCatKerHomologyClass (ChainComplex.next ℤ (p + q))).comp
      ((approxCycle C F r p q).subtype.codRestrict _ fun ⟨_, hx⟩ ↦
        d_eq_zero_of_mem_approxCycle_of_lt C F hbot (by lia) hx)).codRestrict _ fun ⟨x, hx⟩ ↦
        (mem_homologyFiltration_iff C F p (p + q) _).2
          ⟨x, d_eq_zero_of_mem_approxCycle_of_lt C F hbot (by lia) hx, hx.1, rfl⟩)

/-- Surjectivity of `approxCycleToHomologyGraded` for `max p (q + 1) < r`. -/
theorem approxCycleToHomologyGraded_surjective (hbot : ∀ n : ℤ, F (-1) n = ⊥) {r p q : ℤ}
    (hr : max p (q + 1) < r) : Function.Surjective (approxCycleToHomologyGraded C F hbot hr) := by
  intro w; obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  obtain ⟨x, hdx, hx, rfl⟩ := (mem_homologyFiltration_iff C F p (p + q) z).1 hz
  exact ⟨⟨x, by rw [mem_approxCycle_iff]; exact ⟨hx, by rw [hdx]; exact zero_mem _⟩⟩, rfl⟩

/-- Under first-quadrant exhaustiveness, the kernel of `approxCycleToHomologyGraded` is
`approxDenom C F r p q`. -/
theorem ker_approxCycleToHomologyGraded (hbot : ∀ n : ℤ, F (-1) n = ⊥)
    (hexh : ∀ (n : ℤ) (x : C.X n), ∃ p : ℕ, x ∈ F p n)
    (hq : ∀ p q : ℤ, q < 0 → Subsingleton (spectralPage C F 1 p q)) {r p q : ℤ}
    (hr : max p (q + 1) < r) : LinearMap.ker (approxCycleToHomologyGraded C F hbot hr) =
      (approxDenom C F r p q).comap (approxCycle C F r p q).subtype := by
  ext ⟨x, hx⟩
  rw [LinearMap.mem_ker, approxCycleToHomologyGraded, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
    Submodule.mem_comap, Submodule.coe_subtype, approxDenom_eq_approxDenomIn]
  have hdx0 := d_eq_zero_of_mem_approxCycle_of_lt C F hbot (by lia) hx
  change C.moduleCatKerHomologyClass (ChainComplex.next ℤ (p + q)) ⟨x, hdx0⟩ ∈
      homologyFiltration C F (p - 1) (p + q) ↔ x ∈ approxDenomIn C F r p (p + q)
  refine ⟨fun hmemH ↦ ?_, fun hxD ↦ ?_⟩
  · obtain ⟨y, hdy0, hy, hy_eq⟩ := (mem_homologyFiltration_iff C F (p - 1) (p + q) _).1 hmemH
    have hsub0 : C.moduleCatKerHomologyClass (ChainComplex.next ℤ (p + q))
        (⟨x, hdx0⟩ - ⟨y, hdy0⟩) = 0 := by rw [map_sub, hy_eq, sub_self]
    obtain ⟨⟨_, u, rfl⟩, hu_eq⟩ := (C.exact_inclusion_moduleCatKerHomologyClass
      (ChainComplex.next ℤ (p + q)) (ChainComplex.prev ℤ (p + q)) _).1 hsub0
    have hdu : (C.d (p + q + 1) (p + q)).hom u = x - y := congrArg Subtype.val hu_eq
    by_cases hp : p < 0
    · have hxF : x = 0 := by simpa [filtration_eq_bot_of_neg C F hbot hp] using hx.1
      rw [hxF]; exact zero_mem _
    · push Not at hp; obtain ⟨s, hs⟩ := hexh (p + q + 1) u; let b := p + r - 1
      have hxy : x - y ∈ F p (p + q) := sub_mem hx.1 (IsChainFiltration.mono (by lia) _ hy)
      obtain ⟨u₀, hu₀, _, huv⟩ := descend_filtration_of_subsingleton_page_one C F hq
        (by lia : p + q + 1 ≤ b) (by lia : p ≤ b)
        (IsChainFiltration.mono (by lia) _ hs : u ∈ F (b + s) (p + q + 1))
        (d_mem_transport C F (by lia) rfl (hdu ▸ hxy))
      have hdu₀ : (C.d (p + q + 1) (p + q)).hom u₀ = x - y := by
        rw [← hdu, huv, map_add, C.d_comp_d_apply, add_zero]
      rw [show x = y + (C.d (p + q + 1) (p + q)).hom u₀ by rw [hdu₀]; abel, approxDenomIn]
      exact add_mem (Submodule.mem_sup_left ⟨hy, by
          change (C.d _ _).hom y ∈ F _ _; rw [hdy0]; exact zero_mem _⟩)
        (Submodule.mem_sup_right ⟨u₀, ⟨hu₀, d_mem_transport C F (by lia) (by lia : p = b - (r - 1))
          (hdu₀ ▸ hxy)⟩, rfl⟩)
  · rw [approxDenomIn] at hxD; rcases Submodule.mem_sup.1 hxD with ⟨y, hy, _, ⟨u₀, _, rfl⟩, rfl⟩
    have hdy0 : (C.d (p + q) (p + q - 1)).hom y = 0 := by
      have hmem : (C.d (p + q) (p + q - 1)).hom y ∈ F ((p - 1) - (r - 1)) (p + q - 1) := hy.2
      rwa [filtration_eq_bot_of_neg C F hbot (by lia) _, Submodule.mem_bot] at hmem
    rw [mem_homologyFiltration_iff]; refine ⟨y, hdy0, hy.1, ?_⟩; rw [← sub_eq_zero, ← map_sub]
    refine (C.exact_inclusion_moduleCatKerHomologyClass (ChainComplex.next ℤ (p + q))
      (ChainComplex.prev ℤ (p + q)) _).2
      ⟨⟨-(C.d (p + q + 1) (p + q)).hom u₀, -u₀, map_neg _ _⟩, Subtype.ext ?_⟩
    change -(C.d (p + q + 1) (p + q)).hom u₀ = y - (y + (C.d (p + q + 1) (p + q)).hom u₀); abel

/-- **First-quadrant strong convergence**: `E^r_{p, q} ≃ₗ[R] F_p H_{p+q}(C) / F_{p-1} H_{p+q}(C)`
for `max p (q + 1) < r`. -/
noncomputable def spectralPageEquivHomologyGraded (hbot : ∀ n : ℤ, F (-1) n = ⊥)
    (hexh : ∀ (n : ℤ) (x : C.X n), ∃ p : ℕ, x ∈ F p n)
    (hq : ∀ p q : ℤ, q < 0 → Subsingleton (spectralPage C F 1 p q)) {r p q : ℤ}
    (hr : max p (q + 1) < r) : spectralPage C F r p q ≃ₗ[R] homologyFiltration C F p (p + q) ⧸
      (homologyFiltration C F (p - 1) (p + q)).comap (homologyFiltration C F p (p + q)).subtype :=
  (Submodule.quotEquivOfEq _ _ (ker_approxCycleToHomologyGraded C F hbot hexh hq hr)).symm.trans
    ((approxCycleToHomologyGraded C F hbot hr).quotKerEquivOfSurjective
      (approxCycleToHomologyGraded_surjective C F hbot hr))

/-- Action of `spectralPageEquivHomologyGraded` on quotient representatives `[x]`. -/
@[simp] theorem spectralPageEquivHomologyGraded_mk (hbot : ∀ n : ℤ, F (-1) n = ⊥)
    (hexh : ∀ (n : ℤ) (x : C.X n), ∃ p : ℕ, x ∈ F p n)
    (hq : ∀ p q : ℤ, q < 0 → Subsingleton (spectralPage C F 1 p q)) {r p q : ℤ}
    (hr : max p (q + 1) < r) (x : approxCycle C F r p q) :
    spectralPageEquivHomologyGraded C F hbot hexh hq hr (spectralPageMk C F r p q x) =
      approxCycleToHomologyGraded C F hbot hr x := rfl
end Convergence
end Filtration
/-! ### 5. Chain Non-Vacuity and Non-Tautology Witnesses -/
section ChainWitnesses
variable (R : Type u) [Ring R]
/-- Constant-carrier chain complex `C_n = R` with `∂_1 = id_R` and `∂_n = 0` for `n ≠ 1`. -/
@[simps] def unitStepChainComplex : ChainComplex (ModuleCat.{u} R) ℤ where
  X _ := ModuleCat.of R R; d n m := if n = 1 ∧ m = 0 then 𝟙 (ModuleCat.of R R) else 0
  shape _ _ h := by refine ite_eq_right_iff.2 ?_; rintro ⟨rfl, rfl⟩; exact (h rfl).elim
  d_comp_d' n m _ _ _ := by by_cases h₁ : n = 1 ∧ m = 0 <;> simp [h₁]

/-- Two-stage increasing filtration `F_{-1} = 0`, `F_0 C_0 = R`, `F_p = ⊤` for `p ≥ 1`. -/
def unitStepChainFiltration (p n : ℤ) : Submodule R ((unitStepChainComplex R).X n) :=
  if p < 0 then ⊥ else if p = 0 then (if n = 0 then ⊤ else ⊥) else ⊤

/-- `unitStepChainFiltration` is a filtration. -/
instance instIsChainFiltrationUnitStep :
    IsChainFiltration (unitStepChainComplex R) (unitStepChainFiltration R) where
  mono {_ _} _ _ := by
    dsimp [unitStepChainFiltration]; split_ifs <;> first | exact le_rfl | exact bot_le | lia
  d_mem p n m x hx := by
    by_cases hnm : n = 1 ∧ m = 0
    · rcases hnm with ⟨rfl, rfl⟩; by_cases hp0 : p < 0
      · have hx' : x = 0 := by simpa [unitStepChainFiltration, hp0] using hx
        rw [hx', map_zero]; exact zero_mem _
      · by_cases hp1 : p = 0 <;> simp [unitStepChainFiltration, hp0, hp1]
    · rw [show (unitStepChainComplex R).d n m = 0 from
        ite_eq_right_iff.2 fun h ↦ (hnm h).elim]; exact zero_mem _

/-- Submodules violating `IsChainFiltration.d_mem` at `(p, n, m) = (0, 1, 0)`. -/
def unitStepBadChainFiltration (p n : ℤ) : Submodule R ((unitStepChainComplex R).X n) :=
  if p = 0 ∧ n = 0 then ⊥ else ⊤

/-- `E^2_{1, 0} = 0` on `unitStepChainComplex`. -/
theorem subsingleton_spectralPage_unitStep_two :
    Subsingleton (spectralPage (unitStepChainComplex R) (unitStepChainFiltration R) 2 1 0) := by
  refine Subsingleton.intro fun a b ↦ ?_
  suffices ∀ z : spectralPage (unitStepChainComplex R) (unitStepChainFiltration R) 2 1 0, z = 0 by
    rw [this a, this b]
  intro z; obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have hdx := (mem_approxCycle_iff _ _).1 hx |>.2
  rw [show unitStepChainFiltration R (1 - 2) (1 + 0 - 1) = ⊥ by simp [unitStepChainFiltration],
    Submodule.mem_bot] at hdx; have hx0 : x = 0 := hdx
  exact (spectralPageMk_eq_zero_iff _ _).2 (by dsimp; rw [hx0]; exact zero_mem _)
section Nontrivial
variable [Nontrivial R]
/-- Negative witness: `unitStepBadChainFiltration R` is not a chain filtration. -/
theorem not_isChainFiltration_unitStepBadChainFiltration :
    ¬ IsChainFiltration (unitStepChainComplex R) (unitStepBadChainFiltration R) := fun h ↦ by
  let one1 : (unitStepChainComplex R).X 1 := (1 : R)
  have hdx := h.d_mem 0 1 0 (by simp [unitStepBadChainFiltration] : one1 ∈ _)
  rw [show unitStepBadChainFiltration R 0 0 = ⊥ by simp [unitStepBadChainFiltration],
    Submodule.mem_bot] at hdx; exact one_ne_zero (α := R) hdx

/-- Witness `d^1_{1, 0} ≠ 0` for `[Nontrivial R]`. -/
theorem spectralPageDiff_unitStep_ne_zero :
    spectralPageDiff (unitStepChainComplex R) (unitStepChainFiltration R) 1 1 0 ≠ 0 := fun h0 ↦ by
  let one1 : (unitStepChainComplex R).X (1 + 0) := (1 : R)
  have hone : one1 ∈ approxCycle (unitStepChainComplex R) (unitStepChainFiltration R) 1 1 0 := by
    rw [mem_approxCycle_iff]; refine ⟨?_, ?_⟩ <;> simp [unitStepChainFiltration]
  have happ := congr($h0 (spectralPageMk _ _ 1 1 0 ⟨one1, hone⟩))
  rw [spectralPageDiff_mk, LinearMap.zero_apply, spectralPageMk_eq_zero_iff] at happ
  rcases Submodule.mem_sup.1 happ with ⟨_, ⟨y, hy, rfl⟩, _, ⟨w, hw, rfl⟩, hsum⟩
  have hy0 := (mem_approxCycle_iff _ _).1 hy |>.1
  rw [show unitStepChainFiltration R (1 - 1 - 1) ((1 - 1 - 1) + (0 + 1 - 1 + 1)) = ⊥ by
    simp [unitStepChainFiltration], Submodule.mem_bot] at hy0
  have hw0 := (mem_approxCycle_iff _ _).1 hw |>.1
  rw [show unitStepChainFiltration R (1 - 1 + 1 - 1) ((1 - 1 + 1 - 1) + (0 + 1 - 1 - 1 + 2)) = ⊥ by
    simp [unitStepChainFiltration], Submodule.mem_bot] at hw0
  rw [hy0, hw0, map_zero, map_zero, add_zero] at hsum; exact one_ne_zero (α := R) hsum.symm

/-- Witness `Nontrivial E^1_{1, 0}`. -/
theorem nontrivial_spectralPage_unitStep_one :
    Nontrivial (spectralPage (unitStepChainComplex R) (unitStepChainFiltration R) 1 1 0) := by
  by_contra h; rw [not_nontrivial_iff_subsingleton] at h
  exact spectralPageDiff_unitStep_ne_zero R <| LinearMap.ext fun z ↦ by
    rw [Subsingleton.elim z 0, map_zero, LinearMap.zero_apply]
end Nontrivial
end ChainWitnesses
end ChainComplex
/-! ### 6. Decreasingly Filtered Cochain Complexes -/
namespace CochainComplex
section Filtration
variable {R : Type u} [Ring R]
/-- Decreasing filtration `F^p K^n` of a cochain complex `K` by differential-stable submodules. -/
class IsCochainFiltration (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (K.X n)) : Prop where
  /-- Degreewise antitonicity. -/ anti : ∀ {p p' : ℤ}, p ≤ p' → ∀ n : ℤ, F p' n ≤ F p n
  /-- Differential stability. -/ d_mem (p n m : ℤ) {x : K.X n} : x ∈ F p n → (K.d n m).hom x ∈ F p m

/-- Characterization of `IsCochainFiltration` as antitonicity and differential stability. -/
@[simp, grind =] theorem isCochainFiltration_iff (K : CochainComplex (ModuleCat.{v} R) ℤ)
    (F : ℤ → ∀ n : ℤ, Submodule R (K.X n)) : IsCochainFiltration K F ↔
      (∀ {p p' : ℤ}, p ≤ p' → ∀ n : ℤ, F p' n ≤ F p n) ∧
        ∀ (p n m : ℤ) {x : K.X n}, x ∈ F p n → (K.d n m).hom x ∈ F p m :=
  ⟨fun h ↦ ⟨h.anti, h.d_mem⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂⟩⟩
variable (K : CochainComplex (ModuleCat.{v} R) ℤ) (F : ℤ → ∀ n : ℤ, Submodule R (K.X n))
section Subcomplexes
variable [IsCochainFiltration K F]
/-- Stage-`p` filtration subcomplex `F^p K^•` of a decreasingly filtered cochain complex. -/
@[simps X] def cochainSubcomplex (p : ℤ) : CochainComplex (ModuleCat.{v} R) ℤ where
  X n := ModuleCat.of R (F p n)
  d n m := ModuleCat.ofHom <| (K.d n m).hom.restrict fun _ hx ↦ IsCochainFiltration.d_mem p n m hx
  shape _ _ h := ModuleCat.hom_ext <| LinearMap.ext fun _ ↦ Subtype.ext (by simp [K.shape _ _ h])
  d_comp_d' n m k _ _ := ModuleCat.hom_ext <| LinearMap.ext fun ⟨x, _⟩ ↦
    Subtype.ext (K.d_comp_d_apply n m k x)

/-- Inclusion `F^p K^• ⟶ K^•`. -/
@[simps f] def cochainSubcomplexι (p : ℤ) : cochainSubcomplex K F p ⟶ K where
  f n := ModuleCat.ofHom (F p n).subtype; comm' _ _ _ := by ext; rfl

/-- `cochainSubcomplexι` is a monomorphism. -/
instance instMonoCochainSubcomplexι (p : ℤ) : Mono (cochainSubcomplexι K F p) :=
  HomologicalComplex.mono_of_mono_f _ fun n ↦
    (ModuleCat.mono_iff_injective _).2 (F p n).injective_subtype

/-- Transition cochain map `F^{p'} K^• ⟶ F^p K^•` for `p ≤ p'`. -/
@[simps f] def cochainSubcomplexMap {p p' : ℤ} (hp : p ≤ p') :
    cochainSubcomplex K F p' ⟶ cochainSubcomplex K F p where
  f n := ModuleCat.ofHom <| Submodule.inclusion (IsCochainFiltration.anti hp n)
  comm' _ _ _ := by ext; rfl

/-- `cochainSubcomplexMap` is monic. -/
instance instMonoCochainSubcomplexMap {p p' : ℤ}
    (hp : p ≤ p') : Mono (cochainSubcomplexMap K F hp) :=
  HomologicalComplex.mono_of_mono_f _ fun n ↦ (ModuleCat.mono_iff_injective _).2 <|
    Submodule.inclusion_injective (IsCochainFiltration.anti hp n)

/-- Compatibility of the transition map `F^{p'} K^• ⟶ F^p K^•` with inclusion into `K^•`. -/
@[reassoc (attr := simp)] theorem cochainSubcomplexMap_comp_ι {p p' : ℤ} (hp : p ≤ p') :
    cochainSubcomplexMap K F hp ≫ cochainSubcomplexι K F p = cochainSubcomplexι K F p' :=
  HomologicalComplex.hom_ext _ _ fun _ ↦ rfl

/-- Induced decreasing cohomology filtration `F^p H^n(K) = im(H^n(F^p K) ⟶ H^n(K))`. -/
noncomputable def cohomologyFiltration (p n : ℤ) : Submodule R (K.homology n) :=
  LinearMap.range (HomologicalComplex.homologyMap (cochainSubcomplexι K F p) n).hom

/-- Definitional unfolding of `cohomologyFiltration`. -/
theorem cohomologyFiltration_def (p n : ℤ) : cohomologyFiltration K F p n =
    LinearMap.range (HomologicalComplex.homologyMap (cochainSubcomplexι K F p) n).hom := rfl

/-- Antitonicity of the induced cohomology filtration `F^{p'} H^n(K) ≤ F^p H^n(K)` for `p ≤ p'`. -/
theorem cohomologyFiltration_anti {p p' : ℤ} (hp : p ≤ p') (n : ℤ) :
    cohomologyFiltration K F p' n ≤ cohomologyFiltration K F p n := by
  rintro _ ⟨w, rfl⟩; exact ⟨(HomologicalComplex.homologyMap (cochainSubcomplexMap K F hp) n).hom
    w, by rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← HomologicalComplex.homologyMap_comp,
      cochainSubcomplexMap_comp_ι]⟩
end Subcomplexes
/-- Approximate cocycle submodule `Z_r^{p, q} = {x ∈ F^p K^{p+q} | δ x ∈ F^{p+r} K^{p+q+1}}`. -/
def approxCocycle (r p q : ℤ) : Submodule R (K.X (p + q)) :=
  F p (p + q) ⊓ (F (p + r) (p + q + 1)).comap (K.d (p + q) (p + q + 1)).hom

/-- Definitional unfolding of `approxCocycle`. -/
theorem approxCocycle_def (r p q : ℤ) : approxCocycle K F r p q =
    F p (p + q) ⊓ (F (p + r) (p + q + 1)).comap (K.d (p + q) (p + q + 1)).hom := rfl

/-- Membership criterion for the `r`-approximate cocycle submodule `Z_r^{p, q}`. -/
@[simp, grind =] theorem mem_approxCocycle_iff {r p q : ℤ} {x : K.X (p + q)} :
    x ∈ approxCocycle K F r p q ↔
      x ∈ F p (p + q) ∧ (K.d (p + q) (p + q + 1)).hom x ∈ F (p + r) (p + q + 1) := Iff.rfl

/-- Coboundary-plus-filtration denominator `Z_{r-1}^{p+1, q-1} + δ Z_{r-1}^{p-r+1, q+r-2}`. -/
def approxCoboundaryDenom (r p q : ℤ) : Submodule R (K.X (p + q)) :=
  (approxCocycle K F (r - 1) (p + 1) (q - 1)).map (K.XIsoOfEq (by lia)).hom.hom ⊔
    (approxCocycle K F (r - 1) (p - r + 1) (q + r - 2)).map (K.d _ (p + q)).hom

/-- Definitional unfolding of `approxCoboundaryDenom`. -/
theorem approxCoboundaryDenom_def (r p q : ℤ) : approxCoboundaryDenom K F r p q =
    (approxCocycle K F (r - 1) (p + 1) (q - 1)).map (K.XIsoOfEq (by lia)).hom.hom ⊔
      (approxCocycle K F (r - 1) (p - r + 1) (q + r - 2)).map (K.d _ (p + q)).hom := rfl

private def approxCocycleIn (r p n : ℤ) : Submodule R (K.X n) :=
  F p n ⊓ (F (p + r) (n + 1)).comap (K.d n (n + 1)).hom

private lemma approxCocycle_map_XIsoOfEq (r p q n : ℤ) (h : p + q = n) :
    (approxCocycle K F r p q).map (K.XIsoOfEq h).hom.hom = approxCocycleIn K F r p n := by
  subst h; simp [approxCocycle, approxCocycleIn]

private lemma approxCocycle_congr {r r' p p' q q' : ℤ} (hr : r = r') (hp : p = p') (hq : q = q') :
    (approxCocycle K F r p q).map (K.XIsoOfEq (by subst hp hq; rfl : p + q = p' + q')).hom.hom =
      approxCocycle K F r' p' q' := by subst hr hp hq; simp

/-- The coboundary `δ` maps `Z_r^{p, q}` into `Z_r^{p + r, q - r + 1}`. -/
theorem d_mem_approxCocycle (r p q : ℤ) {x : K.X (p + q)} (hx : x ∈ approxCocycle K F r p q) :
    (K.d (p + q) ((p + r) + (q - r + 1))).hom x ∈ approxCocycle K F r (p + r) (q - r + 1) := by
  rw [mem_approxCocycle_iff]
  exact ⟨d_mem_transport K F (by lia) rfl hx.2, by rw [K.d_comp_d_apply]; exact zero_mem _⟩

/-- The coboundary `δ` maps `approxCoboundaryDenom K F r p q` into
`approxCoboundaryDenom K F r (p + r) (q - r + 1)`. -/
theorem d_mem_approxCoboundaryDenom (r p q : ℤ) {x : K.X (p + q)}
    (hx : x ∈ approxCoboundaryDenom K F r p q) :
    (K.d (p + q) ((p + r) + (q - r + 1))).hom x ∈
      approxCoboundaryDenom K F r (p + r) (q - r + 1) := by
  rcases Submodule.mem_sup.1 hx with ⟨_, ⟨y, hy, rfl⟩, _, ⟨_, _, rfl⟩, rfl⟩
  rw [map_add, K.d_comp_d_apply, add_zero, d_XIsoOfEq_hom_apply]; refine Submodule.mem_sup_right ?_
  rw [← approxCocycle_congr K F rfl (by lia : p + 1 = (p + r) - r + 1)
    (by lia : q - 1 = (q - r + 1) + r - 2)]
  exact ⟨(K.XIsoOfEq _).hom.hom y, ⟨y, hy, rfl⟩, d_XIsoOfEq_hom_apply K _ _ y⟩

/-- Cochain spectral page `E_r^{p, q}`. -/
def cochainSpectralPage (r p q : ℤ) : Type v :=
  approxCocycle K F r p q ⧸
    (approxCoboundaryDenom K F r p q).comap (approxCocycle K F r p q).subtype

/-- Definitional unfolding of `cochainSpectralPage`. -/
theorem cochainSpectralPage_def (r p q : ℤ) : cochainSpectralPage K F r p q =
    (approxCocycle K F r p q ⧸
      (approxCoboundaryDenom K F r p q).comap (approxCocycle K F r p q).subtype) := rfl

/-- Additive group on `E_r^{p, q}`. -/
instance instAddCommGroupCochainSpectralPage (r p q : ℤ) :
    AddCommGroup (cochainSpectralPage K F r p q) := Submodule.Quotient.addCommGroup _

/-- `R`-module on `E_r^{p, q}`. -/
instance instModuleCochainSpectralPage (r p q : ℤ) :
    Module R (cochainSpectralPage K F r p q) := Submodule.Quotient.module _

/-- Quotient map `Z_r^{p, q} →ₗ[R] E_r^{p, q}`. -/
def cochainSpectralPageMk (r p q : ℤ) :
    approxCocycle K F r p q →ₗ[R] cochainSpectralPage K F r p q := Submodule.mkQ _

/-- An approximate cocycle vanishes in `E_r^{p, q}` iff it lies in
`approxCoboundaryDenom K F r p q`. -/
@[simp, grind =] theorem cochainSpectralPageMk_eq_zero_iff {r p q : ℤ}
    {x : approxCocycle K F r p q} :
    cochainSpectralPageMk K F r p q x = 0 ↔ x.1 ∈ approxCoboundaryDenom K F r p q :=
  Submodule.Quotient.mk_eq_zero _

/-- Cochain differential `d_r` induced by `δ`. -/
def cochainSpectralPageDiff (r p q : ℤ) :
    cochainSpectralPage K F r p q →ₗ[R] cochainSpectralPage K F r (p + r) (q - r + 1) :=
  Submodule.mapQ _ _ (((K.d _ _).hom.comp (approxCocycle K F r p q).subtype).codRestrict _
    fun ⟨_, hx⟩ ↦ d_mem_approxCocycle K F r p q hx)
    fun ⟨_, _⟩ hxD ↦ d_mem_approxCoboundaryDenom K F r p q hxD

/-- Definitional unfolding of `cochainSpectralPageDiff`. -/
theorem cochainSpectralPageDiff_def (r p q : ℤ) : cochainSpectralPageDiff K F r p q =
    Submodule.mapQ _ _ (((K.d _ _).hom.comp (approxCocycle K F r p q).subtype).codRestrict _
      fun ⟨_, hx⟩ ↦ d_mem_approxCocycle K F r p q hx)
      fun ⟨_, _⟩ hxD ↦ d_mem_approxCoboundaryDenom K F r p q hxD := rfl

/-- Action of `cochainSpectralPageDiff` on a quotient representative `[x]`. -/
@[simp, grind =] theorem cochainSpectralPageDiff_mk (r p q : ℤ) (x : approxCocycle K F r p q) :
    cochainSpectralPageDiff K F r p q (cochainSpectralPageMk K F r p q x) =
      cochainSpectralPageMk K F r (p + r) (q - r + 1)
        ⟨(K.d _ _).hom x.1, d_mem_approxCocycle K F r p q x.2⟩ := rfl

/-- Square-zero law `d_r ∘ d_r = 0` for the cochain spectral page differential. -/
@[simp] theorem cochainSpectralPageDiff_comp_cochainSpectralPageDiff (r p q : ℤ) :
    (cochainSpectralPageDiff K F r (p + r) (q - r + 1)).comp
      (cochainSpectralPageDiff K F r p q) = 0 := by
  ext ⟨x, hx⟩; refine (cochainSpectralPageMk_eq_zero_iff K F).2 ?_
  change (K.d _ _).hom ((K.d _ _).hom x) ∈ _; rw [K.d_comp_d_apply]; exact zero_mem _
section ApproxCocycleFiltrationLemmas
variable [IsCochainFiltration K F]
/-- At page `r = 0`, the approximate cocycle submodule `Z_0^{p, q}` equals `F^p K^{p+q}`. -/
@[simp] theorem approxCocycle_zero (p q : ℤ) : approxCocycle K F 0 p q = F p (p + q) := by
  ext x; simp only [mem_approxCocycle_iff, add_zero, and_iff_left_iff_imp]
  exact fun hx ↦ IsCochainFiltration.d_mem p (p + q) (p + q + 1) hx

/-- Antitonicity of `Z_r^{p, q}` in the page index `r`: `Z_{r'}^{p, q} ≤ Z_r^{p, q}` for
`r ≤ r'`. -/
theorem approxCocycle_antitone_r {r r' : ℤ} (hrr' : r ≤ r') (p q : ℤ) :
    approxCocycle K F r' p q ≤ approxCocycle K F r p q :=
  fun _ hx ↦ ⟨hx.1, IsCochainFiltration.anti (by lia) _ hx.2⟩

/-- Inclusion `approxCoboundaryDenom K F r p q ≤ approxCocycle K F r p q`. -/
theorem approxCoboundaryDenom_le_approxCocycle (r p q : ℤ) :
    approxCoboundaryDenom K F r p q ≤ approxCocycle K F r p q := by
  have hmap : (approxCocycle K F (r - 1) (p - r + 1) (q + r - 2)).map (K.d _ (p + q)).hom =
      (approxCocycleIn K F (r - 1) (p - r + 1) (p + q - 1)).map (K.d (p + q - 1) (p + q)).hom := by
    rw [← approxCocycle_map_XIsoOfEq K F (r - 1) (p - r + 1) (q + r - 2) (p + q - 1) (by lia),
      ← Submodule.map_comp, ← ModuleCat.hom_comp, HomologicalComplex.XIsoOfEq_hom_comp_d]
  rw [approxCoboundaryDenom, approxCocycle_map_XIsoOfEq, hmap]
  refine sup_le (fun _ hx ↦ ⟨IsCochainFiltration.anti (by lia) _ hx.1,
    d_mem_transport K F rfl (by lia) hx.2⟩) ?_
  rintro _ ⟨y, ⟨_, hy₂⟩, rfl⟩; rw [mem_approxCocycle_iff]
  exact ⟨d_mem_transport K F (by lia) (by lia) hy₂, by rw [K.d_comp_d_apply]; exact zero_mem _⟩
end ApproxCocycleFiltrationLemmas
end Filtration
/-! ### 7. Cochain Non-Vacuity and Non-Tautology Witnesses -/
section CochainWitnesses
variable (R : Type u) [Ring R]
/-- Constant-carrier cochain complex `K^n = R` with `δ^0 = id_R` and `δ^n = 0` for `n ≠ 0`. -/
@[simps] def unitStepCochainComplex : CochainComplex (ModuleCat.{u} R) ℤ where
  X _ := ModuleCat.of R R; d n m := if n = 0 ∧ m = 1 then 𝟙 (ModuleCat.of R R) else 0
  shape _ _ h := by refine ite_eq_right_iff.2 ?_; rintro ⟨rfl, rfl⟩; exact (h (by simp)).elim
  d_comp_d' n m _ _ _ := by by_cases h₁ : n = 0 ∧ m = 1 <;> simp [h₁]

/-- Two-stage decreasing filtration `F^p = ⊤` for `p ≤ 0`, `F^1 K^1 = R`, `F^p = ⊥` for `p ≥ 2`. -/
def unitStepCochainFiltration (p n : ℤ) : Submodule R ((unitStepCochainComplex R).X n) :=
  if p ≤ 0 then ⊤ else if p = 1 then (if n = 1 then ⊤ else ⊥) else ⊥

/-- `unitStepCochainFiltration` is a filtration. -/
instance instIsCochainFiltrationUnitStep :
    IsCochainFiltration (unitStepCochainComplex R) (unitStepCochainFiltration R) where
  anti {_ _} _ _ := by
    dsimp [unitStepCochainFiltration]; split_ifs <;> first | exact le_rfl | exact bot_le | lia
  d_mem p n m x hx := by
    by_cases hnm : n = 0 ∧ m = 1
    · rcases hnm with ⟨rfl, rfl⟩; by_cases hp0 : p ≤ 0
      · simp [unitStepCochainFiltration, hp0]
      · by_cases hp1 : p = 1
        · subst hp1; simp [unitStepCochainFiltration]
        · have hx' : x = 0 := by simpa [unitStepCochainFiltration, hp0, hp1] using hx
          rw [hx', map_zero]; exact zero_mem _
    · rw [show (unitStepCochainComplex R).d n m = 0 from
        ite_eq_right_iff.2 fun h ↦ (hnm h).elim]; exact zero_mem _

/-- Submodules violating `IsCochainFiltration.d_mem` at `(p, n, m) = (0, 0, 1)`. -/
def unitStepBadCochainFiltration (p n : ℤ) : Submodule R ((unitStepCochainComplex R).X n) :=
  if p = 0 ∧ n = 1 then ⊥ else ⊤

/-- On `unitStepCochainComplex R`, `E_2^{0, 0}` vanishes unconditionally. -/
theorem subsingleton_cochainSpectralPage_unitStep_two :
    Subsingleton (cochainSpectralPage (unitStepCochainComplex R) (unitStepCochainFiltration R)
      2 0 0) := by
  refine Subsingleton.intro fun a b ↦ ?_
  suffices ∀ z : cochainSpectralPage (unitStepCochainComplex R) (unitStepCochainFiltration R)
      2 0 0, z = 0 by rw [this a, this b]
  intro z; obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have hdx := (mem_approxCocycle_iff _ _).1 hx |>.2
  rw [show unitStepCochainFiltration R (0 + 2) (0 + 0 + 1) = ⊥ by
    simp [unitStepCochainFiltration], Submodule.mem_bot] at hdx; have hx0 : x = 0 := hdx
  exact (cochainSpectralPageMk_eq_zero_iff _ _).2 (by dsimp; rw [hx0]; exact zero_mem _)
section Nontrivial
variable [Nontrivial R]
/-- Negative witness: `unitStepBadCochainFiltration R` is not a cochain filtration. -/
theorem not_isCochainFiltration_unitStepBadCochainFiltration :
    ¬ IsCochainFiltration (unitStepCochainComplex R) (unitStepBadCochainFiltration R) := fun h ↦ by
  let one0 : (unitStepCochainComplex R).X 0 := (1 : R)
  have hdx := h.d_mem 0 0 1 (by simp [unitStepBadCochainFiltration] : one0 ∈ _)
  rw [show unitStepBadCochainFiltration R 0 1 = ⊥ by simp [unitStepBadCochainFiltration],
    Submodule.mem_bot] at hdx; exact one_ne_zero (α := R) hdx

/-- Witness `d_1 ≠ 0` for `[Nontrivial R]`. -/
theorem cochainSpectralPageDiff_unitStep_ne_zero :
    cochainSpectralPageDiff (unitStepCochainComplex R) (unitStepCochainFiltration R) 1 0 0 ≠ 0 := by
  intro h0; let one0 : (unitStepCochainComplex R).X (0 + 0) := (1 : R)
  have hone : one0 ∈ approxCocycle (unitStepCochainComplex R) (unitStepCochainFiltration R) 1 0 0 :=
    by rw [mem_approxCocycle_iff]; refine ⟨?_, ?_⟩ <;> simp [unitStepCochainFiltration]
  have happ := congr($h0 (cochainSpectralPageMk _ _ 1 0 0 ⟨one0, hone⟩))
  rw [cochainSpectralPageDiff_mk, LinearMap.zero_apply, cochainSpectralPageMk_eq_zero_iff] at happ
  rcases Submodule.mem_sup.1 happ with ⟨_, ⟨y, hy, rfl⟩, _, ⟨w, hw, rfl⟩, hsum⟩
  have hy0' := (mem_approxCocycle_iff _ _).1 hy |>.1
  rw [show unitStepCochainFiltration R (0 + 1 + 1) ((0 + 1 + 1) + (0 - 1 + 1 - 1)) = ⊥ by
    simp [unitStepCochainFiltration], Submodule.mem_bot] at hy0'
  have hw0' := (mem_approxCocycle_iff _ _).1 hw |>.1
  rw [show unitStepCochainFiltration R (0 + 1 - 1 + 1) ((0 + 1 - 1 + 1) + (0 - 1 + 1 + 1 - 2)) = ⊥
    by simp [unitStepCochainFiltration], Submodule.mem_bot] at hw0'
  rw [hy0', hw0', map_zero, map_zero, add_zero] at hsum; exact one_ne_zero (α := R) hsum.symm

/-- Witness `Nontrivial E_1^{0, 0}`. -/
theorem nontrivial_cochainSpectralPage_unitStep_one :
    Nontrivial (cochainSpectralPage (unitStepCochainComplex R) (unitStepCochainFiltration R)
      1 0 0) := by
  by_contra h; rw [not_nontrivial_iff_subsingleton] at h
  exact cochainSpectralPageDiff_unitStep_ne_zero R <| LinearMap.ext fun z ↦ by
    rw [Subsingleton.elim z 0, map_zero, LinearMap.zero_apply]
end Nontrivial
end CochainWitnesses
end CochainComplex
