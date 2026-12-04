/-
Tate's odd-prime K_2 Chern character, cyclotomic Galois descent, unconditional surjectivity and
isomorphism over Q, and Soule's higher-twist etale cohomology finiteness (Tate 1976, Soule 1979).
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
public import PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol.SymbolSynthesis
public import PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol.KummerCupPairing
public import PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol.MilnorSymbol
public import PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol.ProjectiveSymbolTower
public import PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol.RootsTensorTwist
public import PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity.BrauerTorsionKernel
public import PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity.CoprimeGaloisDescent
public import PaperLib.NumberTheory.EtaleCohomology.SouleChernSurjectivity.HigherTwistFiniteness
public import PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity.TameSymbolKernel

/-!
# Tate–Soulé Odd-Prime Chern Surjectivity and Higher-Twist Étale Cohomology Finiteness

Let $F$ be a number field with ring of integers $\mathcal{O}_F$, profinite absolute Galois group
$G_F = \mathrm{Gal}(F^{\mathrm{sep}}/F)$, and odd prime $\ell \neq 2$. This synthesis module
unifies Matsumoto's presentation of $K_2(F)$, the Bass–Tate tame exact sequence, Tate's $\ell$-adic
continuous Galois symbol into $\varprojlim_n H^2_{\mathrm{cont}}(G_F, \mu_{\ell^n}^{\otimes 2})$,
coprime Galois descent along $E = F(\mu_\ell)$, Brauer–Hasse–Noether reciprocity on $S$-unramified
torsion, and Bockstein dévissage on higher twists $\mu_{\ell^n}^{\otimes i}$ ($i \ge 2$), following
J. Tate (*Invent. Math.* **36**, 1976, Theorems 3.1 and 6.2) and C. Soulé (*Invent. Math.* **55**,
1979, Theorems 1, 4, and 5).
-/
public section
noncomputable section
namespace PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity
open PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol
  PaperLib.EtaleCohomology.SouleChernSurjectivity IsDedekindDomain TauCeti
  TauCeti.ContCohomology
open scoped PaperLib.NumberTheory.Iwasawa.ContinuousGaloisSymbol
  PaperLib.EtaleCohomology.SouleChernSurjectivity
  PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity
open scoped NumberField

/-! ### 1. Milnor–Bass–Tate Tame Sequence & Integral Calculation over $\mathbb{Z}/\mathbb{Q}$ -/

section MilnorTameSequence

section GeneralDedekind
variable (R F : Type*) [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F]

/-- Local Bass–Tate tame symbol homomorphism on `MilnorK2 F` at a height-one prime `v` of `R`. -/
@[expose]
def milnorLocalTameHom (v : HeightOneSpectrum R) : MilnorK2 F →+ Additive (R ⧸ v.asIdeal)ˣ :=
  MilnorK2.liftSymb (tameSymbolBiaddHom R F v)
    (fun _ _ hab ↦ tameSymbolBiaddHom_eq_zero_of_add_eq_one v hab)
/-- `milnorLocalTameHom` evaluates on `{a, b}` to `Additive.ofMul (tameSymbol v a b)`. -/
@[simp] theorem milnorLocalTameHom_milnorSymb (v : HeightOneSpectrum R) (a b : Fˣ) :
    milnorLocalTameHom R F v (milnorSymb F a b) = Additive.ofMul (tameSymbol v a b) := by
  change MilnorK2.liftSymb (tameSymbolBiaddHom R F v) _ (milnorSymb F a b) = _
  rw [MilnorK2.liftSymb_milnorSymb, tameSymbolBiaddHom_apply]
/-- **Global Milnor–Bass–Tate tame boundary** on `MilnorK2 F`. -/
@[expose]
def milnorTameBoundary :
    MilnorK2 F →+ (Π₀ v : HeightOneSpectrum R, Additive (R ⧸ v.asIdeal)ˣ) :=
  MilnorK2.liftSymb (globalTameBoundaryHom R F)
    (fun _ _ hab ↦ globalTameBoundaryHom_eq_zero_of_add_eq_one hab)
/-- `milnorTameBoundary R F` evaluates on `{a, b}` to `globalTameBoundaryHom R F`. -/
@[simp] theorem milnorTameBoundary_milnorSymb (a b : Fˣ) :
    milnorTameBoundary R F (milnorSymb F a b) =
      globalTameBoundaryHom R F (Additive.ofMul a) (Additive.ofMul b) :=
  MilnorK2.liftSymb_milnorSymb _ _ a b
/-- Coordinate evaluation of `milnorTameBoundary R F` at `v` recovers `milnorLocalTameHom`. -/
theorem milnorTameBoundary_apply_place (x : MilnorK2 F) (v : HeightOneSpectrum R) :
    milnorTameBoundary R F x v = milnorLocalTameHom R F v x := by
  let ev : (Π₀ w : HeightOneSpectrum R, Additive (R ⧸ w.asIdeal)ˣ) →+ Additive (R ⧸ v.asIdeal)ˣ :=
    { toFun := fun f ↦ f v, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  change ev.comp (milnorTameBoundary R F) x = milnorLocalTameHom R F v x
  refine DFunLike.congr_fun (MilnorK2.hom_ext.mpr fun a b ↦ ?_) x
  change milnorTameBoundary R F (milnorSymb F a b) v = milnorLocalTameHom R F v (milnorSymb F a b)
  rw [milnorTameBoundary_milnorSymb, globalTameBoundaryHom_apply, toMul_ofMul, toMul_ofMul,
    milnorLocalTameHom_milnorSymb]
/-- **The integral tame kernel** $K_2^{\mathrm{tame}}(R) = \ker(\partial)$ inside `MilnorK2 F`. -/
@[expose]
def milnorTameKernel : AddSubgroup (MilnorK2 F) := (milnorTameBoundary R F).ker
/-- Away-from-$S$ Bass–Tate tame boundary homomorphism on `MilnorK2 F`. -/
@[expose]
def milnorSTameBoundary (S : Set (HeightOneSpectrum R)) :
    MilnorK2 F →+ (Π₀ v : { v : HeightOneSpectrum R // v ∉ S }, Additive (R ⧸ v.1.asIdeal)ˣ) :=
  MilnorK2.liftSymb (sTameBoundaryHom R F S)
    (fun _ _ hab ↦ sTameBoundaryHom_eq_zero_of_add_eq_one S hab)
/-- `milnorSTameBoundary R F S` evaluates on `{a, b}` to `sTameBoundaryHom R F S`. -/
@[simp] theorem milnorSTameBoundary_milnorSymb (S : Set (HeightOneSpectrum R)) (a b : Fˣ) :
    milnorSTameBoundary R F S (milnorSymb F a b) =
      sTameBoundaryHom R F S (Additive.ofMul a) (Additive.ofMul b) :=
  MilnorK2.liftSymb_milnorSymb _ _ a b
/-- Coordinate evaluation of `milnorSTameBoundary R F S` at a prime `v ∉ S`. -/
theorem milnorSTameBoundary_apply_place (S : Set (HeightOneSpectrum R)) (x : MilnorK2 F)
    (v : { v : HeightOneSpectrum R // v ∉ S }) :
    milnorSTameBoundary R F S x v = milnorLocalTameHom R F v.1 x := by
  let ev : (Π₀ w : { w : HeightOneSpectrum R // w ∉ S }, Additive (R ⧸ w.1.asIdeal)ˣ) →+
      Additive (R ⧸ v.1.asIdeal)ˣ :=
    { toFun := fun f ↦ f v, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  change ev.comp (milnorSTameBoundary R F S) x = milnorLocalTameHom R F v.1 x
  refine DFunLike.congr_fun (MilnorK2.hom_ext.mpr fun a b ↦ ?_) x
  change milnorSTameBoundary R F S (milnorSymb F a b) v =
    milnorLocalTameHom R F v.1 (milnorSymb F a b)
  rw [milnorSTameBoundary_milnorSymb, sTameBoundaryHom_apply, toMul_ofMul, toMul_ofMul,
    milnorLocalTameHom_milnorSymb]
/-- **The $S$-tame kernel** $K_2^{\mathrm{tame}}(R_S) = \ker(\partial_S)$ inside `MilnorK2 F`. -/
@[expose]
def milnorSTameKernel (S : Set (HeightOneSpectrum R)) : AddSubgroup (MilnorK2 F) :=
  (milnorSTameBoundary R F S).ker
/-- Global $R$-unit symbols lie in `milnorTameKernel R F`. -/
theorem unitsMap_milnorSymb_mem_milnorTameKernel (u₁ u₂ : Rˣ) :
    milnorSymb F (Units.map (algebraMap R F).toMonoidHom u₁)
      (Units.map (algebraMap R F).toMonoidHom u₂) ∈ milnorTameKernel R F := by
  rw [milnorTameKernel, AddMonoidHom.mem_ker, milnorTameBoundary_milnorSymb]
  exact globalTameBoundaryHom_unitsMap_algebraMap u₁ u₂
/-- $S$-unit symbols lie in `milnorSTameKernel R F S`. -/
theorem sUnit_milnorSymb_mem_milnorSTameKernel (S : Set (HeightOneSpectrum R))
    (u₁ u₂ : S.unit F) : milnorSymb F (u₁ : Fˣ) (u₂ : Fˣ) ∈ milnorSTameKernel R F S := by
  rw [milnorSTameKernel, AddMonoidHom.mem_ker]
  exact sTameBoundaryHom_sUnit S u₁ u₂
end GeneralDedekind

/-- Membership in `milnorTameKernel R F` holds iff every local tame symbol vanishes. -/
theorem mem_milnorTameKernel_iff {R F : Type*} [CommRing R] [IsDedekindDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] {x : MilnorK2 F} :
    x ∈ milnorTameKernel R F ↔ ∀ v : HeightOneSpectrum R, milnorLocalTameHom R F v x = 0 := by
  rw [milnorTameKernel, AddMonoidHom.mem_ker, DFinsupp.ext_iff]
  exact forall_congr' fun v ↦ by rw [DFinsupp.zero_apply, milnorTameBoundary_apply_place]
/-- Membership in `milnorSTameKernel R F S` holds iff local tame symbols outside `S` vanish. -/
theorem mem_milnorSTameKernel_iff {R F : Type*} [CommRing R] [IsDedekindDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] {S : Set (HeightOneSpectrum R)} {x : MilnorK2 F} :
    x ∈ milnorSTameKernel R F S ↔
      ∀ v : HeightOneSpectrum R, v ∉ S → milnorLocalTameHom R F v x = 0 := by
  rw [milnorSTameKernel, AddMonoidHom.mem_ker, DFinsupp.ext_iff]
  refine ⟨fun h v hv ↦ ?_, fun h ⟨v, hv⟩ ↦ ?_⟩
  · simpa only [DFinsupp.zero_apply, milnorSTameBoundary_apply_place] using h ⟨v, hv⟩
  · rw [DFinsupp.zero_apply, milnorSTameBoundary_apply_place]
    exact h v hv
/-- Monotonicity of `milnorSTameKernel R F S` in `S`. -/
theorem milnorSTameKernel_mono {R F : Type*} [CommRing R] [IsDedekindDomain R] [Field F]
    [Algebra R F] [IsFractionRing R F] {S T : Set (HeightOneSpectrum R)} (hST : S ⊆ T) :
    milnorSTameKernel R F S ≤ milnorSTameKernel R F T :=
  fun _ hx ↦ mem_milnorSTameKernel_iff.mpr fun v hvT ↦
    mem_milnorSTameKernel_iff.mp hx v fun hvS ↦ hvT (hST hvS)
/-- `MilnorK2 F` is generated as an additive group by symbols `milnorSymbHom F a b`. -/
theorem milnorSymbHom_closure_eq_top (F : Type*) [Field F] :
    AddSubgroup.closure { g : MilnorK2 F | ∃ a b : Additive Fˣ, milnorSymbHom F a b = g } = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine MilnorK2.induction_on x (fun a b ↦ AddSubgroup.subset_closure
    ⟨Additive.ofMul a, Additive.ofMul b, milnorSymbHom_ofMul F a b⟩)
    fun _ _ hy hz ↦ AddSubgroup.add_mem _ hy hz

private lemma scs_milnorTameBoundary_symbHom (a b : Additive ℚˣ) :
    milnorTameBoundary ℤ ℚ (milnorSymbHom ℚ a b) = globalTameBoundaryHom ℤ ℚ a b := by
  obtain ⟨u, rfl⟩ := Additive.ofMul.surjective a
  obtain ⟨v, rfl⟩ := Additive.ofMul.surjective b
  rw [milnorSymbHom_ofMul, milnorTameBoundary_milnorSymb]
private lemma scs_ratSymbHom_steinberg (a b : ℚˣ) (hab : (a : ℚ) + b = 1) :
    milnorSymbHom ℚ (Additive.ofMul a) (Additive.ofMul b) = 0 := by
  rw [milnorSymbHom_ofMul]
  exact milnorSymb_eq_zero_of_add_eq_one hab

/-- **Milnor's Theorem 11.6 (Surjectivity of `milnorTameBoundary ℤ ℚ`)**. -/
theorem milnorTameBoundary_int_rat_surjective : Function.Surjective (milnorTameBoundary ℤ ℚ) :=
  ratTameBoundary_surjective (milnorSymbHom ℚ) (milnorTameBoundary ℤ ℚ)
    scs_milnorTameBoundary_symbHom
/-- **Milnor's Theorem 11.6 (`milnorTameKernel ℤ ℚ` is generated by `{-1, -1}`)**. -/
theorem milnorTameKernel_int_rat_eq_zmultiples :
    milnorTameKernel ℤ ℚ = AddSubgroup.zmultiples (milnorSymb ℚ (-1) (-1)) := by
  simpa only [milnorTameKernel, milnorSymbHom_ofMul] using
    ratTameBoundary_ker_eq_zmultiples (milnorSymbHom ℚ) scs_ratSymbHom_steinberg
      (milnorSymbHom_closure_eq_top ℚ) (milnorTameBoundary ℤ ℚ) scs_milnorTameBoundary_symbHom
/-- Archimedean real sign homomorphism `MilnorK2 ℚ →+ ZMod 2`. -/
@[expose]
def milnorRatRealSignHom : MilnorK2 ℚ →+ ZMod 2 :=
  MilnorK2.liftSymb realSignSteinbergHom
    (fun _ _ hab ↦ realSignSteinbergHom_eq_zero_of_add_eq_one hab)
/-- `milnorRatRealSignHom` evaluates on `{a, b}` to `ratSignHom a * ratSignHom b`. -/
@[simp] theorem milnorRatRealSignHom_milnorSymb (a b : ℚˣ) :
    milnorRatRealSignHom (milnorSymb ℚ a b) =
      ratSignHom (Additive.ofMul a) * ratSignHom (Additive.ofMul b) :=
  MilnorK2.liftSymb_milnorSymb _ _ a b
/-- Canonical generator `⟨{-1, -1}, ...⟩` of `milnorTameKernel ℤ ℚ`. -/
@[expose]
def milnorTameKernelIntGenerator : milnorTameKernel ℤ ℚ :=
  ⟨milnorSymb ℚ (-1) (-1), by
    simpa using unitsMap_milnorSymb_mem_milnorTameKernel ℤ ℚ (-1 : ℤˣ) (-1 : ℤˣ)⟩
/-- `milnorTameKernelIntGenerator` is non-zero in `milnorTameKernel ℤ ℚ`. -/
theorem milnorTameKernelIntGenerator_ne_zero : milnorTameKernelIntGenerator ≠ 0 := by
  intro h0
  have hsign : milnorRatRealSignHom (milnorTameKernelIntGenerator : MilnorK2 ℚ) = 0 := by
    rw [congrArg Subtype.val h0, AddSubgroup.coe_zero, map_zero]
  change milnorRatRealSignHom (milnorSymb ℚ (-1) (-1)) = 0 at hsign
  rw [milnorRatRealSignHom_milnorSymb, ratSignHom_apply_neg_one, mul_one] at hsign
  exact one_ne_zero hsign
/-- Every element of `milnorTameKernel ℤ ℚ` is `2`-torsion (`2 • x = 0`). -/
theorem two_nsmul_milnorTameKernel_int_rat (x : milnorTameKernel ℤ ℚ) : 2 • x = 0 :=
  Subtype.ext <| two_nsmul_eq_zero_of_mem_ratTameBoundary_ker (milnorSymbHom ℚ)
    scs_ratSymbHom_steinberg (milnorSymbHom_closure_eq_top ℚ) (milnorTameBoundary ℤ ℚ)
    scs_milnorTameBoundary_symbHom x.2
/-- `milnorTameKernelIntGenerator` (`⟨milnorSymb ℚ (-1) (-1), ...⟩`) has exact order `2`. -/
theorem addOrderOf_milnorTameKernelIntGenerator : addOrderOf milnorTameKernelIntGenerator = 2 :=
  addOrderOf_eq_prime (two_nsmul_milnorTameKernel_int_rat milnorTameKernelIntGenerator)
    milnorTameKernelIntGenerator_ne_zero
/-- **Unconditional Integral Tame Kernel Isomorphism** `milnorTameKernel ℤ ℚ ≃+ ZMod 2`. -/
@[expose]
def milnorTameKernelIntEquivZModTwo : milnorTameKernel ℤ ℚ ≃+ ZMod 2 :=
  ratTameKernelAddEquivZModTwo (milnorSymbHom ℚ)
    (fun a b hab ↦ by
      rw [milnorSymbHom_ofMul]
      exact milnorSymb_eq_zero_of_add_eq_one hab)
    (milnorSymbHom_closure_eq_top ℚ) (milnorTameBoundary ℤ ℚ)
    (fun a b ↦ by
      obtain ⟨u, rfl⟩ := Additive.ofMul.surjective a
      obtain ⟨v, rfl⟩ := Additive.ofMul.surjective b
      rw [milnorSymbHom_ofMul, milnorTameBoundary_milnorSymb])
    milnorRatRealSignHom fun a b ↦ by
      obtain ⟨u, rfl⟩ := Additive.ofMul.surjective a
      obtain ⟨v, rfl⟩ := Additive.ofMul.surjective b
      rw [milnorSymbHom_ofMul, milnorRatRealSignHom_milnorSymb, realSignSteinbergHom_apply]
/-- `milnorTameKernelIntEquivZModTwo` sends `milnorTameKernelIntGenerator` to `1`. -/
@[simp] theorem milnorTameKernelIntEquivZModTwo_generator :
    milnorTameKernelIntEquivZModTwo milnorTameKernelIntGenerator = 1 := by
  change milnorRatRealSignHom (milnorSymb ℚ (-1) (-1)) = 1
  rw [milnorRatRealSignHom_milnorSymb, ratSignHom_apply_neg_one, mul_one]
/-- Scoped finiteness instance for `milnorTameKernel ℤ ℚ`. -/
scoped instance instFiniteMilnorTameKernelIntRat : Finite (milnorTameKernel ℤ ℚ) :=
  Finite.of_equiv (ZMod 2) milnorTameKernelIntEquivZModTwo.symm.toEquiv
/-- Exact cardinality `Nat.card (milnorTameKernel ℤ ℚ) = 2`. -/
theorem natCard_milnorTameKernel_int_rat : Nat.card (milnorTameKernel ℤ ℚ) = 2 :=
  (Nat.card_congr milnorTameKernelIntEquivZModTwo.toEquiv).trans (Nat.card_zmod 2)
/-- Right `ℤ_[ℓ]`-scalar action on `TensorProduct ℤ (milnorTameKernel R F) ℤ_[ℓ]`. -/
scoped instance instSMulPadicIntTensorMilnorTameKernel (R F : Type*) [CommRing R]
    [IsDedekindDomain R] [Field F] [Algebra R F] [IsFractionRing R F] (ℓ : ℕ) [Fact ℓ.Prime] :
    SMul ℤ_[ℓ] (TensorProduct ℤ (milnorTameKernel R F) ℤ_[ℓ]) where
  smul a t := (TensorProduct.comm ℤ (milnorTameKernel R F) ℤ_[ℓ]).symm
    (a • TensorProduct.comm ℤ (milnorTameKernel R F) ℤ_[ℓ] t)
/-- Right `ℤ_[ℓ]`-module structure on `TensorProduct ℤ (milnorTameKernel R F) ℤ_[ℓ]`. -/
scoped instance instModulePadicIntTensorMilnorTameKernel (R F : Type*) [CommRing R]
    [IsDedekindDomain R] [Field F] [Algebra R F] [IsFractionRing R F] (ℓ : ℕ) [Fact ℓ.Prime] :
    Module ℤ_[ℓ] (TensorProduct ℤ (milnorTameKernel R F) ℤ_[ℓ]) :=
  Function.Injective.module ℤ_[ℓ]
    (TensorProduct.comm ℤ (milnorTameKernel R F) ℤ_[ℓ]).toAddMonoidHom
    (TensorProduct.comm ℤ (milnorTameKernel R F) ℤ_[ℓ]).injective fun a x ↦
      (TensorProduct.comm ℤ (milnorTameKernel R F) ℤ_[ℓ]).apply_symm_apply
        (a • TensorProduct.comm ℤ (milnorTameKernel R F) ℤ_[ℓ] x)
/-- Right `ℤ_[ℓ]`-scalar action on `TensorProduct ℤ (milnorSTameKernel R F S) ℤ_[ℓ]`. -/
scoped instance instSMulPadicIntTensorMilnorSTameKernel (R F : Type*) [CommRing R]
    [IsDedekindDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) (ℓ : ℕ) [Fact ℓ.Prime] :
    SMul ℤ_[ℓ] (TensorProduct ℤ (milnorSTameKernel R F S) ℤ_[ℓ]) where
  smul a t := (TensorProduct.comm ℤ (milnorSTameKernel R F S) ℤ_[ℓ]).symm
    (a • TensorProduct.comm ℤ (milnorSTameKernel R F S) ℤ_[ℓ] t)
/-- Right `ℤ_[ℓ]`-module structure on `TensorProduct ℤ (milnorSTameKernel R F S) ℤ_[ℓ]`. -/
scoped instance instModulePadicIntTensorMilnorSTameKernel (R F : Type*) [CommRing R]
    [IsDedekindDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    (S : Set (HeightOneSpectrum R)) (ℓ : ℕ) [Fact ℓ.Prime] :
    Module ℤ_[ℓ] (TensorProduct ℤ (milnorSTameKernel R F S) ℤ_[ℓ]) :=
  Function.Injective.module ℤ_[ℓ]
    (TensorProduct.comm ℤ (milnorSTameKernel R F S) ℤ_[ℓ]).toAddMonoidHom
    (TensorProduct.comm ℤ (milnorSTameKernel R F S) ℤ_[ℓ]).injective fun a x ↦
      (TensorProduct.comm ℤ (milnorSTameKernel R F S) ℤ_[ℓ]).apply_symm_apply
        (a • TensorProduct.comm ℤ (milnorSTameKernel R F S) ℤ_[ℓ] x)
/-- Scalar action of `a : ℤ_[ℓ]` on pure tensors in `milnorTameKernel R F ⊗[ℤ] ℤ_[ℓ]`. -/
@[simp] theorem smul_tmul_milnorTameKernel {R F : Type*} [CommRing R] [IsDedekindDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] {ℓ : ℕ} [Fact ℓ.Prime] (a c : ℤ_[ℓ])
    (x : milnorTameKernel R F) : a • (x ⊗ₜ[ℤ] c) = x ⊗ₜ[ℤ] (a * c) := by
  change (TensorProduct.comm ℤ (milnorTameKernel R F) ℤ_[ℓ]).symm
    (a • TensorProduct.comm ℤ (milnorTameKernel R F) ℤ_[ℓ] (x ⊗ₜ[ℤ] c)) = x ⊗ₜ[ℤ] (a * c)
  rw [TensorProduct.comm_tmul, TensorProduct.smul_tmul', smul_eq_mul,
    TensorProduct.comm_symm_tmul]
/-- Scalar action of `a : ℤ_[ℓ]` on pure tensors in `milnorSTameKernel R F S ⊗[ℤ] ℤ_[ℓ]`. -/
@[simp] theorem smul_tmul_milnorSTameKernel {R F : Type*} [CommRing R] [IsDedekindDomain R]
    [Field F] [Algebra R F] [IsFractionRing R F] {S : Set (HeightOneSpectrum R)} {ℓ : ℕ}
    [Fact ℓ.Prime] (a c : ℤ_[ℓ]) (x : milnorSTameKernel R F S) :
    a • (x ⊗ₜ[ℤ] c) = x ⊗ₜ[ℤ] (a * c) := by
  change (TensorProduct.comm ℤ (milnorSTameKernel R F S) ℤ_[ℓ]).symm
    (a • TensorProduct.comm ℤ (milnorSTameKernel R F S) ℤ_[ℓ] (x ⊗ₜ[ℤ] c)) = x ⊗ₜ[ℤ] (a * c)
  rw [TensorProduct.comm_tmul, TensorProduct.smul_tmul', smul_eq_mul,
    TensorProduct.comm_symm_tmul]
/-- **Unconditional Odd-Prime $\mathbb{Z}_\ell$-Tame Kernel Vanishing** (`ℓ ≠ 2`). -/
theorem subsingleton_milnorTameKernelInt_tensor_padicInt (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) :
    Subsingleton (TensorProduct ℤ (milnorTameKernel ℤ ℚ) ℤ_[ℓ]) :=
  ratTameKernelTensorPadicIntSubsingleton (milnorSymbHom ℚ) scs_ratSymbHom_steinberg
    (milnorSymbHom_closure_eq_top ℚ) (milnorTameBoundary ℤ ℚ)
    scs_milnorTameBoundary_symbHom ℓ hℓ

end MilnorTameSequence

/-! ### 2. Unconditional Finiteness of $S$-Unramified Twisted Cohomology Over Every Number Field -/

section UnramifiedTwistedCohomology

/-- **Cohomological primitive-root untwisting** `H2 (G_E, MuTensorTwo E m) ≃+ H2 (G_E, μ_m)`. -/
@[expose]
def h2MuTensorTwoZetaEquiv (E : Type*) [Field E] (m : ℕ) [NeZero m] {ζ : E}
    (hζ : IsPrimitiveRoot ζ m) :
    H2 (AbsoluteGaloisGroup E) (MuTensorTwo E m) ≃+
      H2 (AbsoluteGaloisGroup E) (KummerCoeff E m) :=
  muTensorTwoZetaH2EquivOfFixed E m
    (hζ.map_of_injective (algebraMap E (SeparableClosure E)).injective)
    (fun g ↦ TauCeti.smul_kummerCoeff_eq_self hζ g _)
/-- **$S$-unramified $H^2_S(G_E, \mu_m^{\otimes 2})$ subgroup** over `NumberField E` with `hζ`. -/
@[expose]
def unramifiedOutsideH2MuTensorTwo (E : Type) [Field E] [NumberField E]
    (S : Finset (HeightOneSpectrum (𝓞 E))) (m : ℕ) [NeZero m] {ζ : E}
    (hζ : IsPrimitiveRoot ζ m) :
    AddSubgroup (H2 (AbsoluteGaloisGroup E) (MuTensorTwo E m)) :=
  (unramifiedOutsideH2Kummer E S m).comap (h2MuTensorTwoZetaEquiv E m hζ).toAddMonoidHom
/-- Untwisting isomorphism onto `unramifiedOutsideH2Kummer E S m`. -/
@[expose]
def unramifiedOutsideH2MuTensorTwoEquiv (E : Type) [Field E] [NumberField E]
    (S : Finset (HeightOneSpectrum (𝓞 E))) (m : ℕ) [NeZero m] {ζ : E}
    (hζ : IsPrimitiveRoot ζ m) :
    unramifiedOutsideH2MuTensorTwo E S m hζ ≃+ unramifiedOutsideH2Kummer E S m where
  toFun x := ⟨h2MuTensorTwoZetaEquiv E m hζ x.1, x.2⟩
  invFun y := ⟨(h2MuTensorTwoZetaEquiv E m hζ).symm y.1, by
    change h2MuTensorTwoZetaEquiv E m hζ ((h2MuTensorTwoZetaEquiv E m hζ).symm y.1) ∈
      unramifiedOutsideH2Kummer E S m
    rw [AddEquiv.apply_symm_apply]
    exact y.2⟩
  left_inv x := Subtype.ext ((h2MuTensorTwoZetaEquiv E m hζ).symm_apply_apply x.1)
  right_inv y := Subtype.ext ((h2MuTensorTwoZetaEquiv E m hζ).apply_symm_apply y.1)
  map_add' x y := Subtype.ext ((h2MuTensorTwoZetaEquiv E m hζ).map_add x.1 y.1)
/-- **Unconditional finiteness of `unramifiedOutsideH2MuTensorTwo E S m hζ`**. -/
theorem finite_unramifiedOutsideH2MuTensorTwo (E : Type) [Field E] [NumberField E]
    (S : Finset (HeightOneSpectrum (𝓞 E))) (m : ℕ) [NeZero m] {ζ : E}
    (hζ : IsPrimitiveRoot ζ m) : Finite (unramifiedOutsideH2MuTensorTwo E S m hζ) :=
  Finite.of_equiv (unramifiedOutsideH2Kummer E S m)
    (unramifiedOutsideH2MuTensorTwoEquiv E S m hζ).symm.toEquiv
/-- Scoped finiteness instance for `unramifiedOutsideH2MuTensorTwo`. -/
scoped instance instFiniteUnramifiedOutsideH2MuTensorTwo (E : Type) [Field E] [NumberField E]
    (S : Finset (HeightOneSpectrum (𝓞 E))) (m : ℕ) [NeZero m] {ζ : E}
    (hζ : IsPrimitiveRoot ζ m) : Finite (unramifiedOutsideH2MuTensorTwo E S m hζ) :=
  finite_unramifiedOutsideH2MuTensorTwo E S m hζ
/-- **Exact odd-exponent cardinality** `m ^ (S.card - 1)` of `unramifiedOutsideH2MuTensorTwo`. -/
theorem natCard_unramifiedOutsideH2MuTensorTwo_of_nonempty_of_odd (E : Type) [Field E]
    [NumberField E] {S : Finset (HeightOneSpectrum (𝓞 E))} (hS : S.Nonempty) {m : ℕ}
    (hm : Odd m) {ζ : E} (hζ : IsPrimitiveRoot ζ m) :
    have _ : NeZero m := ⟨hm.pos.ne'⟩
    Nat.card (unramifiedOutsideH2MuTensorTwo E S m hζ) = m ^ (S.card - 1) := by
  have _ : NeZero m := ⟨hm.pos.ne'⟩
  exact (Nat.card_congr (unramifiedOutsideH2MuTensorTwoEquiv E S m hζ).toEquiv).trans
    (natCard_unramifiedOutsideH2Kummer_of_nonempty_of_odd E hS hm)
/-- **Single-place / empty vanishing** of `unramifiedOutsideH2MuTensorTwo` (`S.card ≤ 1`). -/
theorem subsingleton_unramifiedOutsideH2MuTensorTwo_of_card_le_one_of_odd (E : Type) [Field E]
    [NumberField E] {S : Finset (HeightOneSpectrum (𝓞 E))} (hS : S.card ≤ 1) {m : ℕ}
    (hm : Odd m) {ζ : E} (hζ : IsPrimitiveRoot ζ m) :
    have _ : NeZero m := ⟨hm.pos.ne'⟩
    Subsingleton (unramifiedOutsideH2MuTensorTwo E S m hζ) := by
  have _ : NeZero m := ⟨hm.pos.ne'⟩
  have _ : Subsingleton (unramifiedOutsideH2Kummer E S m) :=
    subsingleton_unramifiedOutsideH2Kummer_of_card_le_one_of_odd E hS hm
  exact (unramifiedOutsideH2MuTensorTwoEquiv E S m hζ).injective.subsingleton
/-- **Universal Galois restriction-corestriction formula on `H2`**: `cor ∘ res = [E : F] • id`. -/
theorem galoisH2Cor_galoisH2Res_eq_finrank_nsmul (F E : Type*) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (σ : E →ₐ[F] SeparableClosure F)
    (PF : Type*) [AddCommGroup PF] [TopologicalSpace PF] [DiscreteTopology PF]
    [DistribMulAction (AbsoluteGaloisGroup F) PF] [ContinuousSMul (AbsoluteGaloisGroup F) PF]
    (PE : Type*) [AddCommGroup PE] [TopologicalSpace PE] [DiscreteTopology PE]
    [DistribMulAction (AbsoluteGaloisGroup E) PE] [ContinuousSMul (AbsoluteGaloisGroup E) PE]
    (fP : PF →+ PE)
    (hfP : ∀ (g : AbsoluteGaloisGroup E) (z : PF),
      fP ((absoluteGaloisGroupEquivFixingSubgroup F E σ :
        AbsoluteGaloisGroup E →ₜ* ↥σ.fieldRange.fixingSubgroup) g • z) = g • fP z)
    (gP : PE →+ PF)
    (hgP : ∀ (h : ↥σ.fieldRange.fixingSubgroup) (z : PE),
      gP (((absoluteGaloisGroupEquivFixingSubgroup F E σ).symm :
        ↥σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup E) h • z) = h • gP z)
    (hinv : ∀ z : PF, gP (fP z) = z) (c : H2 (AbsoluteGaloisGroup F) PF) :
    galoisH2Cor F E σ PE PF gP hgP (galoisH2Res F E σ PF PE fP hfP c) =
      Module.finrank F E • c := by
  let U := σ.fieldRange.fixingSubgroup
  let φ : AbsoluteGaloisGroup E →ₜ* ↥U := absoluteGaloisGroupEquivFixingSubgroup F E σ
  let ψ : ↥U →ₜ* AbsoluteGaloisGroup E := (absoluteGaloisGroupEquivFixingSubgroup F E σ).symm
  have hOpen : IsOpen (U : Set (AbsoluteGaloisGroup F)) := isOpen_fixingSubgroup_fieldRange F E σ
  have _ : Finite (AbsoluteGaloisGroup F ⧸ U) := U.quotient_finite_of_isOpen hOpen
  have _ : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hcomp_eq : ∀ (u : ↥U) (m : PF), (gP.comp fP) ((φ.comp ψ) u • m) = u • (gP.comp fP) m :=
    fun u m ↦ by
      change gP (fP (φ (ψ u) • m)) = u • gP (fP m)
      rw [hfP (ψ u) m, hgP u (fP m)]
  let mapPE := explicitMap2 (AbsoluteGaloisGroup E) PE (↥U) PF ψ gP
    continuous_of_discreteTopology hgP
  let mapPF := explicitMap2 (↥U) PF (AbsoluteGaloisGroup E) PE φ fP
    continuous_of_discreteTopology hfP
  change explicitCor2 (AbsoluteGaloisGroup F) PF U hOpen
      (mapPE.comp mapPF (explicitRes2 (AbsoluteGaloisGroup F) PF U c)) = Module.finrank F E • c
  rw [← explicitMap2_comp (↥U) PF (AbsoluteGaloisGroup E) PE φ fP continuous_of_discreteTopology
    hfP (↥U) PF ψ gP continuous_of_discreteTopology hgP hcomp_eq]
  have hid_map : explicitMap2 (↥U) PF (↥U) PF (φ.comp ψ) (gP.comp fP)
      continuous_of_discreteTopology hcomp_eq = AddMonoidHom.id (H2 (↥U) PF) :=
    (explicitMap2_congr_of_eq _ _ _ _ _ _ _ _
      (ContinuousMonoidHom.ext fun u ↦
        (absoluteGaloisGroupEquivFixingSubgroup F E σ).apply_symm_apply u)
      (AddMonoidHom.ext hinv)).trans (explicitMap2_id (↥U) PF)
  have hidx : U.index = Module.finrank F E := by
    have hg := galoisSubgroup_index F E σ
    rwa [galoisSubgroup_toSubgroup] at hg
  rw [hid_map, AddMonoidHom.id_apply, explicitCor2_comp_res2, hidx]
/-- `muTensorTwoCorCoeff` is a left inverse to `muTensorTwoResCoeff`. -/
@[simp] theorem muTensorTwoCorCoeff_muTensorTwoResCoeff (F E : Type*) [Field F] [Field E]
    [Algebra F E] (m : ℕ) (σ : E →ₐ[F] SeparableClosure F) (z : MuTensorTwo F m) :
    muTensorTwoCorCoeff F E m σ (muTensorTwoResCoeff F E m σ z) = z := by
  refine MuTensorTwo.inductionOn
      (motive := fun w ↦ muTensorTwoCorCoeff F E m σ (muTensorTwoResCoeff F E m σ w) = w) z
      (fun x y ↦ ?_) fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, h₁, h₂]
  rw [muTensorTwoResCoeff_pairing, muTensorTwoCorCoeff_pairing, kummerCoeffMapSymm_kummerCoeffMap,
    kummerCoeffMapSymm_kummerCoeffMap]
/-- **Restriction-corestriction formula on `MuTensorTwo`**: `cor ∘ res = [E : F] • id`. -/
theorem muTensorTwoH2Cor_muTensorTwoH2Res (F E : Type*) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (m : ℕ) (σ : E →ₐ[F] SeparableClosure F)
    (c : H2 (AbsoluteGaloisGroup F) (MuTensorTwo F m)) :
    muTensorTwoH2Cor F E m σ (muTensorTwoH2Res F E m σ c) = Module.finrank F E • c :=
  galoisH2Cor_galoisH2Res_eq_finrank_nsmul F E σ (MuTensorTwo F m) (MuTensorTwo E m)
    (muTensorTwoResCoeff F E m σ) (muTensorTwoResCoeff_smul F E m σ)
    (muTensorTwoCorCoeff F E m σ) (muTensorTwoCorCoeff_smul F E m σ)
    (muTensorTwoCorCoeff_muTensorTwoResCoeff F E m σ) c
/-- **Cyclotomic injectivity of `muTensorTwoH2Res`** at every prime-power level `ℓ ^ n`. -/
theorem muTensorTwoH2Res_cyclotomic_injective (F E : Type*) [Field F] [Field E] [Algebra F E]
    (σ : E →ₐ[F] SeparableClosure F) (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    [IsCyclotomicExtension {ℓ} F E] (n : ℕ) :
    Function.Injective (muTensorTwoH2Res F E (ℓ ^ n) σ) := by
  have _ : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {ℓ} F E
  have hcop := cyclotomic_finrank_coprime_pow F E hℓ.out n
  refine Function.LeftInverse.injective
    (g := fun y ↦ coprimeModularInverse (Module.finrank F E) (ℓ ^ n) hcop •
      muTensorTwoH2Cor F E (ℓ ^ n) σ y) fun c ↦ ?_
  dsimp only
  rw [muTensorTwoH2Cor_muTensorTwoH2Res]
  exact coprimeModularInverse_nsmul_cancel
    (nsmul_H2_eq_zero (nsmul_muTensorTwo_eq_zero (ℓ ^ n))) hcop c
/-- **Cyclotomic surjectivity of `muTensorTwoH2Cor`** at every prime-power level `ℓ ^ n`. -/
theorem muTensorTwoH2Cor_cyclotomic_surjective (F E : Type*) [Field F] [Field E] [Algebra F E]
    (σ : E →ₐ[F] SeparableClosure F) (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    [IsCyclotomicExtension {ℓ} F E] (n : ℕ) :
    have _ : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {ℓ} F E
    Function.Surjective (muTensorTwoH2Cor F E (ℓ ^ n) σ) := by
  have _ : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {ℓ} F E
  have hcop := cyclotomic_finrank_coprime_pow F E hℓ.out n
  dsimp only
  intro c
  refine ⟨muTensorTwoH2Res F E (ℓ ^ n) σ
    (coprimeModularInverse (Module.finrank F E) (ℓ ^ n) hcop • c), ?_⟩
  rw [muTensorTwoH2Cor_muTensorTwoH2Res]
  exact nsmul_coprimeModularInverse_cancel
    (nsmul_H2_eq_zero (nsmul_muTensorTwo_eq_zero (ℓ ^ n))) hcop c

section CyclotomicPullbackNumberField
variable (F E : Type) [Field F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] SeparableClosure F) (S_E : Finset (HeightOneSpectrum (𝓞 E)))
  (ℓ : ℕ) [hℓ : Fact ℓ.Prime] [IsCyclotomicExtension {ℓ} F E]
/-- **$S_E$-unramified cyclotomic $H^2_S(G_F, \mu_\ell^{\otimes 2})$** over arbitrary `F`. -/
@[expose]
def unramifiedCyclotomicH2MuTensorTwo :
    AddSubgroup (H2 (AbsoluteGaloisGroup F) (MuTensorTwo F ℓ)) :=
  have _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  (unramifiedOutsideH2MuTensorTwo E S_E ℓ
    (IsCyclotomicExtension.zeta_spec ℓ F E)).comap (muTensorTwoH2Res F E ℓ σ)
/-- Restricted Galois restriction homomorphism out of `unramifiedCyclotomicH2MuTensorTwo`. -/
@[expose]
def unramifiedCyclotomicH2MuTensorTwoRes :
    have _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
    unramifiedCyclotomicH2MuTensorTwo F E σ S_E ℓ →+
      unramifiedOutsideH2MuTensorTwo E S_E ℓ (IsCyclotomicExtension.zeta_spec ℓ F E) :=
  have _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  { toFun := fun x ↦ ⟨muTensorTwoH2Res F E ℓ σ x.1, x.2⟩
    map_zero' := Subtype.ext (muTensorTwoH2Res F E ℓ σ).map_zero
    map_add' := fun x y ↦ Subtype.ext ((muTensorTwoH2Res F E ℓ σ).map_add x.1 y.1) }
/-- **Injectivity of cyclotomic restriction on `unramifiedCyclotomicH2MuTensorTwo`**. -/
theorem unramifiedCyclotomicH2MuTensorTwoRes_injective :
    Function.Injective (unramifiedCyclotomicH2MuTensorTwoRes F E σ S_E ℓ) := by
  intro x y hxy
  apply Subtype.ext
  have hinj := muTensorTwoH2Res_cyclotomic_injective F E σ ℓ 1
  rw [pow_one] at hinj
  exact hinj (congrArg Subtype.val hxy)
/-- **Unconditional finiteness of `unramifiedCyclotomicH2MuTensorTwo`** for every `F`. -/
theorem finite_unramifiedCyclotomicH2MuTensorTwo :
    Finite (unramifiedCyclotomicH2MuTensorTwo F E σ S_E ℓ) := by
  have _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  exact Finite.of_injective (unramifiedCyclotomicH2MuTensorTwoRes F E σ S_E ℓ)
    (unramifiedCyclotomicH2MuTensorTwoRes_injective F E σ S_E ℓ)
/-- Scoped finiteness instance for `unramifiedCyclotomicH2MuTensorTwo`. -/
scoped instance instFiniteUnramifiedCyclotomicH2MuTensorTwo :
    Finite (unramifiedCyclotomicH2MuTensorTwo F E σ S_E ℓ) :=
  finite_unramifiedCyclotomicH2MuTensorTwo F E σ S_E ℓ
end CyclotomicPullbackNumberField

/-- **Quantitative odd-prime bound** `Nat.card ≤ ℓ ^ (S_E.card - 1)` over every field `F`. -/
theorem natCard_unramifiedCyclotomicH2MuTensorTwo_le (F E : Type) [Field F]
    [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] SeparableClosure F)
    {S_E : Finset (HeightOneSpectrum (𝓞 E))} (hS : S_E.Nonempty) (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (hodd : ℓ ≠ 2) [IsCyclotomicExtension {ℓ} F E] :
    Nat.card (unramifiedCyclotomicH2MuTensorTwo F E σ S_E ℓ) ≤ ℓ ^ (S_E.card - 1) := by
  have _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have hle := Nat.card_le_card_of_injective (unramifiedCyclotomicH2MuTensorTwoRes F E σ S_E ℓ)
    (unramifiedCyclotomicH2MuTensorTwoRes_injective F E σ S_E ℓ)
  rwa [natCard_unramifiedOutsideH2MuTensorTwo_of_nonempty_of_odd E hS
    (hℓ.out.odd_of_ne_two hodd)] at hle
/-- **Odd-prime single-place / empty vanishing** (`Subsingleton`) whenever `S_E.card ≤ 1`. -/
theorem subsingleton_unramifiedCyclotomicH2MuTensorTwo_of_card_le_one (F E : Type) [Field F]
    [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] SeparableClosure F)
    {S_E : Finset (HeightOneSpectrum (𝓞 E))} (hS : S_E.card ≤ 1) (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (hodd : ℓ ≠ 2) [IsCyclotomicExtension {ℓ} F E] :
    Subsingleton (unramifiedCyclotomicH2MuTensorTwo F E σ S_E ℓ) := by
  have _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have _ : Subsingleton
      (unramifiedOutsideH2MuTensorTwo E S_E ℓ (IsCyclotomicExtension.zeta_spec ℓ F E)) :=
    subsingleton_unramifiedOutsideH2MuTensorTwo_of_card_le_one_of_odd E hS
      (hℓ.out.odd_of_ne_two hodd) (IsCyclotomicExtension.zeta_spec ℓ F E)
  exact (unramifiedCyclotomicH2MuTensorTwoRes_injective F E σ S_E ℓ).subsingleton

/-! #### Arbitrary Twist Weight $i \ge 1$ (`MuTwistPower`) Cyclotomic Pullback Finiteness -/

/-- Recursive `ZMod m`-linear untwisting `MuTwistPower E m i ≃ₗ[ZMod m] KummerCoeff E m`. -/
@[expose]
def muTwistPowerZetaLinearEquiv (E : Type) [Field E] (m : ℕ) [NeZero m] {ζ : E}
    (hζ : IsPrimitiveRoot ζ m) : ∀ i : ℕ, MuTwistPower E m i ≃ₗ[ZMod m] KummerCoeff E m
  | 0 => ((muTwistPowerZeroLinearEquiv E m).trans ULift.moduleEquiv).trans
      (muTensorZetaKummerLinearEquiv E m
        (hζ.map_of_injective (algebraMap E (SeparableClosure E)).injective))
  | i + 1 =>
    let eK := muTensorZetaKummerLinearEquiv E m
      (hζ.map_of_injective (algebraMap E (SeparableClosure E)).injective)
    ((muTwistPowerSuccEquiv E m i).trans
      (TensorProduct.congr ((muTwistPowerZetaLinearEquiv E m hζ i).trans eK.symm)
        (LinearEquiv.refl (ZMod m) (KummerCoeff E m)))).trans
      (TensorProduct.lid (ZMod m) (KummerCoeff E m))
private lemma scs_smul_muTwistPower_eq_self_of_isPrimitiveRoot {E : Type} [Field E] {m : ℕ}
    [NeZero m] {ζ : E} (hζ : IsPrimitiveRoot ζ m) :
    ∀ (i : ℕ) (g : AbsoluteGaloisGroup E) (z : MuTwistPower E m i), g • z = z
  | 0, g, z => muTwistPower_zero_smul E m g z
  | i + 1, g, z => by
    let eS := muTwistPowerSuccEquiv E m i
    rw [← eS.symm_apply_apply z]
    refine TensorProduct.inductionOn (motive := fun w ↦ g • eS.symm w = eS.symm w) (eS z)
      (fun u x ↦ ?_) fun _ _ h₁ h₂ ↦ by rw [map_add, smul_add, h₁, h₂]
    rw [muTwistPowerSuccEquiv_symm_tmul_smul,
      scs_smul_muTwistPower_eq_self_of_isPrimitiveRoot hζ i g u,
      TauCeti.smul_kummerCoeff_eq_self hζ g x]
/-- Cohomological untwisting `H2 (G_E, MuTwistPower E m i) ≃+ H2 (G_E, KummerCoeff E m)`. -/
@[expose]
def h2MuTwistPowerZetaEquiv (E : Type) [Field E] (m : ℕ) [NeZero m] {ζ : E}
    (hζ : IsPrimitiveRoot ζ m) (i : ℕ) :
    H2 (AbsoluteGaloisGroup E) (MuTwistPower E m i) ≃+
      H2 (AbsoluteGaloisGroup E) (KummerCoeff E m) :=
  explicitCoeff2Equiv (AbsoluteGaloisGroup E) (MuTwistPower E m i)
    (muTwistPowerZetaLinearEquiv E m hζ i).toAddEquiv
    continuous_of_discreteTopology continuous_of_discreteTopology fun g z ↦ by
      rw [scs_smul_muTwistPower_eq_self_of_isPrimitiveRoot hζ i g z,
        TauCeti.smul_kummerCoeff_eq_self hζ g]
/-- $S$-unramified weight-$i$ subgroup `unramifiedOutsideH2MuTwistPower E S m hζ i`. -/
@[expose]
def unramifiedOutsideH2MuTwistPower (E : Type) [Field E] [NumberField E]
    (S : Finset (HeightOneSpectrum (𝓞 E))) (m : ℕ) [NeZero m] {ζ : E}
    (hζ : IsPrimitiveRoot ζ m) (i : ℕ) :
    AddSubgroup (H2 (AbsoluteGaloisGroup E) (MuTwistPower E m i)) :=
  (unramifiedOutsideH2Kummer E S m).comap (h2MuTwistPowerZetaEquiv E m hζ i).toAddMonoidHom
/-- Base-change `ZMod m`-linear equivalence `MuTwistPower F m i ≃ₗ[ZMod m] MuTwistPower E m i`. -/
@[expose]
def muTwistPowerMapEquiv (F E : Type) [Field F] [Field E] [Algebra F E]
    (σ : E →ₐ[F] SeparableClosure F) (m : ℕ) :
    ∀ i : ℕ, MuTwistPower F m i ≃ₗ[ZMod m] MuTwistPower E m i
  | 0 => (muTwistPowerZeroLinearEquiv F m).trans (muTwistPowerZeroLinearEquiv E m).symm
  | i + 1 =>
    let kEq : KummerCoeff F m ≃ₗ[ZMod m] KummerCoeff E m :=
      { toLinearMap := (kummerCoeffMap F m E σ).toZModLinearMap m
        invFun := kummerCoeffMapSymm F m E σ
        left_inv := kummerCoeffMapSymm_kummerCoeffMap F m E σ
        right_inv := kummerCoeffMap_kummerCoeffMapSymm F m E σ }
    ((muTwistPowerSuccEquiv F m i).trans
      (TensorProduct.congr (muTwistPowerMapEquiv F E σ m i) kEq)).trans
      (muTwistPowerSuccEquiv E m i).symm
/-- Galois equivariance of `muTwistPowerMapEquiv`. -/
theorem muTwistPowerMapEquiv_smul (F E : Type) [Field F] [Field E] [Algebra F E]
    (σ : E →ₐ[F] SeparableClosure F) (m : ℕ) :
    ∀ (i : ℕ) (g : AbsoluteGaloisGroup E) (z : MuTwistPower F m i),
      (muTwistPowerMapEquiv F E σ m i).toAddMonoidHom
        ((absoluteGaloisGroupEquivFixingSubgroup F E σ :
          AbsoluteGaloisGroup E →ₜ* ↥σ.fieldRange.fixingSubgroup) g • z) =
        g • (muTwistPowerMapEquiv F E σ m i).toAddMonoidHom z
  | 0, g, z => by
    change muTwistPowerMapEquiv F E σ m 0
        (((absoluteGaloisGroupEquivFixingSubgroup F E σ g : ↥σ.fieldRange.fixingSubgroup) :
          AbsoluteGaloisGroup F) • z) = g • muTwistPowerMapEquiv F E σ m 0 z
    rw [muTwistPower_zero_smul, muTwistPower_zero_smul]
  | i + 1, g, z => by
    let eF := muTwistPowerSuccEquiv F m i
    rw [← eF.symm_apply_apply z]
    refine TensorProduct.inductionOn (motive := fun w ↦
      (muTwistPowerMapEquiv F E σ m (i + 1)).toAddMonoidHom
        ((absoluteGaloisGroupEquivFixingSubgroup F E σ :
          AbsoluteGaloisGroup E →ₜ* ↥σ.fieldRange.fixingSubgroup) g • eF.symm w) =
        g • (muTwistPowerMapEquiv F E σ m (i + 1)).toAddMonoidHom (eF.symm w))
      (eF z) (fun u x ↦ ?_)
      fun _ _ h₁ h₂ ↦ by rw [map_add, smul_add, map_add, map_add, smul_add, h₁, h₂]
    change (muTwistPowerSuccEquiv E m i).symm
        (((muTwistPowerMapEquiv F E σ m i).toAddMonoidHom
            (((absoluteGaloisGroupEquivFixingSubgroup F E σ g :
              ↥σ.fieldRange.fixingSubgroup) : AbsoluteGaloisGroup F) • u)) ⊗ₜ
          kummerCoeffMap F m E σ (((absoluteGaloisGroupEquivFixingSubgroup F E σ g :
            ↥σ.fieldRange.fixingSubgroup) : AbsoluteGaloisGroup F) • x)) =
      (muTwistPowerSuccEquiv E m i).symm
        ((g • (muTwistPowerMapEquiv F E σ m i).toAddMonoidHom u) ⊗ₜ
          (g • kummerCoeffMap F m E σ x))
    exact congrArg₂ (fun v₁ v₂ ↦ (muTwistPowerSuccEquiv E m i).symm (v₁ ⊗ₜ v₂))
      (muTwistPowerMapEquiv_smul F E σ m i g u) (kummerCoeffMap_smul F m E σ g x)
/-- Galois equivariance of `(muTwistPowerMapEquiv F E σ m i).symm`. -/
theorem muTwistPowerMapEquiv_symm_smul (F E : Type) [Field F] [Field E] [Algebra F E]
    (σ : E →ₐ[F] SeparableClosure F) (m i : ℕ) (h : ↥σ.fieldRange.fixingSubgroup)
    (w : MuTwistPower E m i) :
    (muTwistPowerMapEquiv F E σ m i).symm.toAddMonoidHom
        (((absoluteGaloisGroupEquivFixingSubgroup F E σ).symm :
          ↥σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup E) h • w) =
      h • (muTwistPowerMapEquiv F E σ m i).symm.toAddMonoidHom w := by
  let e := muTwistPowerMapEquiv F E σ m i
  let ψ : ↥σ.fieldRange.fixingSubgroup →ₜ* AbsoluteGaloisGroup E :=
    (absoluteGaloisGroupEquivFixingSubgroup F E σ).symm
  apply e.injective
  have h1 := muTwistPowerMapEquiv_smul F E σ m i (ψ h) (e.symm w)
  have hfix : (absoluteGaloisGroupEquivFixingSubgroup F E σ :
      AbsoluteGaloisGroup E →ₜ* ↥σ.fieldRange.fixingSubgroup) (ψ h) = h :=
    (absoluteGaloisGroupEquivFixingSubgroup F E σ).apply_symm_apply h
  have h2 : e.toAddMonoidHom (h • e.symm w) = ψ h • e.toAddMonoidHom (e.symm w) := by
    simpa only [hfix] using h1
  change e (e.symm (ψ h • w)) = e.toAddMonoidHom (h • e.symm w)
  rw [e.apply_symm_apply, h2]
  exact congrArg (fun v ↦ ψ h • v) (e.apply_symm_apply w).symm
/-- Galois restriction $H^2(G_F, \mu_m^{\otimes i}) \to H^2(G_E, \mu_m^{\otimes i})$. -/
@[expose]
def muTwistPowerH2Res (F E : Type) [Field F] [Field E] [Algebra F E]
    (σ : E →ₐ[F] SeparableClosure F) (m i : ℕ) :
    H2 (AbsoluteGaloisGroup F) (MuTwistPower F m i) →+
      H2 (AbsoluteGaloisGroup E) (MuTwistPower E m i) :=
  galoisH2Res F E σ (MuTwistPower F m i) (MuTwistPower E m i)
    (muTwistPowerMapEquiv F E σ m i).toAddMonoidHom (muTwistPowerMapEquiv_smul F E σ m i)
/-- Galois corestriction $H^2(G_E, \mu_m^{\otimes i}) \to H^2(G_F, \mu_m^{\otimes i})$. -/
@[expose]
def muTwistPowerH2Cor (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (σ : E →ₐ[F] SeparableClosure F) (m i : ℕ) :
    H2 (AbsoluteGaloisGroup E) (MuTwistPower E m i) →+
      H2 (AbsoluteGaloisGroup F) (MuTwistPower F m i) :=
  galoisH2Cor F E σ (MuTwistPower E m i) (MuTwistPower F m i)
    (muTwistPowerMapEquiv F E σ m i).symm.toAddMonoidHom
    (muTwistPowerMapEquiv_symm_smul F E σ m i)
/-- `muTwistPowerH2Cor ∘ muTwistPowerH2Res = [E : F] • id`. -/
theorem muTwistPowerH2Cor_muTwistPowerH2Res (F E : Type) [Field F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (σ : E →ₐ[F] SeparableClosure F) (m i : ℕ)
    (c : H2 (AbsoluteGaloisGroup F) (MuTwistPower F m i)) :
    muTwistPowerH2Cor F E σ m i (muTwistPowerH2Res F E σ m i c) = Module.finrank F E • c :=
  galoisH2Cor_galoisH2Res_eq_finrank_nsmul F E σ (MuTwistPower F m i) (MuTwistPower E m i)
    (muTwistPowerMapEquiv F E σ m i).toAddMonoidHom (muTwistPowerMapEquiv_smul F E σ m i)
    (muTwistPowerMapEquiv F E σ m i).symm.toAddMonoidHom
    (muTwistPowerMapEquiv_symm_smul F E σ m i) (muTwistPowerMapEquiv F E σ m i).symm_apply_apply c
/-- **Cyclotomic injectivity of `muTwistPowerH2Res`** at every prime-power level `ℓ ^ n`. -/
theorem muTwistPowerH2Res_cyclotomic_injective (F E : Type) [Field F] [Field E] [Algebra F E]
    (σ : E →ₐ[F] SeparableClosure F) (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    [IsCyclotomicExtension {ℓ} F E] (n i : ℕ) :
    Function.Injective (muTwistPowerH2Res F E σ (ℓ ^ n) i) := by
  have _ : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {ℓ} F E
  have hcop := cyclotomic_finrank_coprime_pow F E hℓ.out n
  refine Function.LeftInverse.injective
    (g := fun y ↦ coprimeModularInverse (Module.finrank F E) (ℓ ^ n) hcop •
      muTwistPowerH2Cor F E σ (ℓ ^ n) i y) fun c ↦ ?_
  dsimp only
  rw [muTwistPowerH2Cor_muTwistPowerH2Res]
  exact coprimeModularInverse_nsmul_cancel
    (nsmul_H2_eq_zero (nsmul_muTwistPower_eq_zero F (ℓ ^ n) i)) hcop c
/-- **$S_E$-unramified cyclotomic weight-$i$ cohomology** over an arbitrary base field `F`. -/
@[expose]
def unramifiedCyclotomicH2MuTwistPower (F E : Type) [Field F]
    [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] SeparableClosure F)
    (S_E : Finset (HeightOneSpectrum (𝓞 E))) (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    [IsCyclotomicExtension {ℓ} F E] (i : ℕ) :
    AddSubgroup (H2 (AbsoluteGaloisGroup F) (MuTwistPower F ℓ i)) :=
  have _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  (unramifiedOutsideH2MuTwistPower E S_E ℓ
    (IsCyclotomicExtension.zeta_spec ℓ F E) i).comap (muTwistPowerH2Res F E σ ℓ i)

private lemma scs_exists_inj_to_kummer (F E : Type) [Field F] [Field E]
    [NumberField E] [Algebra F E] (σ : E →ₐ[F] SeparableClosure F)
    (S_E : Finset (HeightOneSpectrum (𝓞 E))) (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    [IsCyclotomicExtension {ℓ} F E] (i : ℕ) :
    ∃ f : unramifiedCyclotomicH2MuTwistPower F E σ S_E ℓ i →
      unramifiedOutsideH2Kummer E S_E ℓ, Function.Injective f := by
  have _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  let hζ := IsCyclotomicExtension.zeta_spec ℓ F E
  have hinj1 := muTwistPowerH2Res_cyclotomic_injective F E σ ℓ 1 i
  rw [pow_one] at hinj1
  exact ⟨fun x ↦ ⟨h2MuTwistPowerZetaEquiv E ℓ hζ i (muTwistPowerH2Res F E σ ℓ i x.1), x.2⟩,
    fun x y hxy ↦ Subtype.ext <|
      hinj1 ((h2MuTwistPowerZetaEquiv E ℓ hζ i).injective (congrArg Subtype.val hxy))⟩

/-- **Unconditional finiteness of `unramifiedCyclotomicH2MuTwistPower`** for all `i ≥ 0`. -/
theorem finite_unramifiedCyclotomicH2MuTwistPower (F E : Type) [Field F]
    [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] SeparableClosure F)
    (S_E : Finset (HeightOneSpectrum (𝓞 E))) (ℓ : ℕ) [Fact ℓ.Prime]
    [IsCyclotomicExtension {ℓ} F E] (i : ℕ) :
    Finite (unramifiedCyclotomicH2MuTwistPower F E σ S_E ℓ i) := by
  obtain ⟨f, hf⟩ := scs_exists_inj_to_kummer F E σ S_E ℓ i
  exact Finite.of_injective f hf
/-- **Quantitative odd-prime weight-$i$ bound** `Nat.card ≤ ℓ ^ (S_E.card - 1)` over `F`. -/
theorem natCard_unramifiedCyclotomicH2MuTwistPower_le (F E : Type) [Field F]
    [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] SeparableClosure F)
    {S_E : Finset (HeightOneSpectrum (𝓞 E))} (hS : S_E.Nonempty) (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (hodd : ℓ ≠ 2) [IsCyclotomicExtension {ℓ} F E] (i : ℕ) :
    Nat.card (unramifiedCyclotomicH2MuTwistPower F E σ S_E ℓ i) ≤ ℓ ^ (S_E.card - 1) := by
  obtain ⟨f, hf⟩ := scs_exists_inj_to_kummer F E σ S_E ℓ i
  have hle := Nat.card_le_card_of_injective f hf
  rwa [natCard_unramifiedOutsideH2Kummer_of_nonempty_of_odd E hS
    (hℓ.out.odd_of_ne_two hodd)] at hle
/-- Single-place / empty vanishing of `unramifiedCyclotomicH2MuTwistPower` (`S_E.card ≤ 1`). -/
theorem subsingleton_unramifiedCyclotomicH2MuTwistPower_of_card_le_one (F E : Type) [Field F]
    [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] SeparableClosure F)
    {S_E : Finset (HeightOneSpectrum (𝓞 E))} (hS : S_E.card ≤ 1) (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (hodd : ℓ ≠ 2) [IsCyclotomicExtension {ℓ} F E] (i : ℕ) :
    Subsingleton (unramifiedCyclotomicH2MuTwistPower F E σ S_E ℓ i) := by
  have _ : Subsingleton (unramifiedOutsideH2Kummer E S_E ℓ) :=
    subsingleton_unramifiedOutsideH2Kummer_of_card_le_one_of_odd E hS (hℓ.out.odd_of_ne_two hodd)
  obtain ⟨_, hf⟩ := scs_exists_inj_to_kummer F E σ S_E ℓ i
  exact hf.subsingleton

end UnramifiedTwistedCohomology

/-! ### 3. Tate–Soulé Odd-Prime Chern Character, Cyclotomic Descent & Isomorphism over `ℚ` -/

section TateSouleChernAndDescent

/-- **Tame-kernel $\ell$-adic Tate–Soulé Chern homomorphism** into `MuTensorTwoH2Tower F ℓ`. -/
@[expose]
def tameKernelPadicChernMap (R F : Type*) [CommRing R] [IsDedekindDomain R] [Field F] [CharZero F]
    [Algebra R F] [IsFractionRing R F] (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    milnorTameKernel R F →+ MuTensorTwoH2Tower F ℓ :=
  (padicTateChernHom F ℓ (Ne.isUnit (Nat.cast_ne_zero.mpr hℓ.out.ne_zero))).comp
    (milnorTameKernel R F).subtype
/-- Level-`n` evaluation of `tameKernelPadicChernMap` recovers `tateGaloisSymbol` at `ℓ ^ n`. -/
@[simp] theorem eval_tameKernelPadicChernMap (R F : Type*) [CommRing R] [IsDedekindDomain R]
    [Field F] [CharZero F] [Algebra R F] [IsFractionRing R F] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (n : ℕ) (x : milnorTameKernel R F) :
    ProjectiveH2Tower.eval n (tameKernelPadicChernMap R F ℓ x) =
      tateGaloisSymbol F (ℓ ^ n)
        (isUnit_natCast_pow_of_isUnit (Ne.isUnit (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)) n) x.1 :=
  rfl
/-- **$S$-tame-kernel $\ell$-adic Tate–Soulé Chern homomorphism** on `milnorSTameKernel`. -/
@[expose]
def sTameKernelPadicChernMap (R F : Type*) [CommRing R] [IsDedekindDomain R] [Field F] [CharZero F]
    [Algebra R F] [IsFractionRing R F] (S : Set (HeightOneSpectrum R))
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] : milnorSTameKernel R F S →+ MuTensorTwoH2Tower F ℓ :=
  (padicTateChernHom F ℓ (Ne.isUnit (Nat.cast_ne_zero.mpr hℓ.out.ne_zero))).comp
    (milnorSTameKernel R F S).subtype
/-- Level-`n` evaluation of `sTameKernelPadicChernMap` recovers `tateGaloisSymbol` at `ℓ ^ n`. -/
@[simp] theorem eval_sTameKernelPadicChernMap (R F : Type*) [CommRing R] [IsDedekindDomain R]
    [Field F] [CharZero F] [Algebra R F] [IsFractionRing R F] (S : Set (HeightOneSpectrum R))
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (n : ℕ) (x : milnorSTameKernel R F S) :
    ProjectiveH2Tower.eval n (sTameKernelPadicChernMap R F S ℓ x) =
      tateGaloisSymbol F (ℓ ^ n)
        (isUnit_natCast_pow_of_isUnit (Ne.isUnit (Nat.cast_ne_zero.mpr hℓ.out.ne_zero)) n) x.1 :=
  rfl
/-- **$\mathbb{Z}_\ell$-linear tame-kernel Tate–Soulé Chern homomorphism**. -/
@[expose]
def tameKernelPadicChernLinear (R F : Type*) [CommRing R] [IsDedekindDomain R] [Field F]
    [CharZero F] [Algebra R F] [IsFractionRing R F] (ℓ : ℕ) [Fact ℓ.Prime] :
    TensorProduct ℤ (milnorTameKernel R F) ℤ_[ℓ] →ₗ[ℤ_[ℓ]] MuTensorTwoH2Tower F ℓ :=
  let φ := tameKernelPadicChernMap R F ℓ
  let base := ((LinearMap.liftBaseChange ℤ_[ℓ] φ.toIntLinearMap).toAddMonoidHom).comp
    (TensorProduct.comm ℤ (milnorTameKernel R F) ℤ_[ℓ]).toAddMonoidHom
  { toFun := base, map_add' := base.map_add
    map_smul' := fun a t ↦ by
      refine TensorProduct.inductionOn t (fun x c ↦ ?_) fun _ _ h₁ h₂ ↦ by
        rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
      change base (a • (x ⊗ₜ[ℤ] c)) = a • base (x ⊗ₜ[ℤ] c)
      rw [smul_tmul_milnorTameKernel]
      change LinearMap.liftBaseChange ℤ_[ℓ] φ.toIntLinearMap ((a * c) ⊗ₜ[ℤ] x) =
        a • LinearMap.liftBaseChange ℤ_[ℓ] φ.toIntLinearMap (c ⊗ₜ[ℤ] x)
      rw [LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, mul_smul] }
/-- `tameKernelPadicChernLinear` sends `x ⊗ₜ c` to `c • tameKernelPadicChernMap R F ℓ x`. -/
@[simp] theorem tameKernelPadicChernLinear_tmul (R F : Type*) [CommRing R] [IsDedekindDomain R]
    [Field F] [CharZero F] [Algebra R F] [IsFractionRing R F] (ℓ : ℕ) [Fact ℓ.Prime]
    (x : milnorTameKernel R F) (c : ℤ_[ℓ]) :
    tameKernelPadicChernLinear R F ℓ (x ⊗ₜ[ℤ] c) = c • tameKernelPadicChernMap R F ℓ x :=
  LinearMap.liftBaseChange_tmul ℤ_[ℓ] (tameKernelPadicChernMap R F ℓ).toIntLinearMap c x
/-- **$\mathbb{Z}_\ell$-linear $S$-tame-kernel Tate–Soulé Chern homomorphism**. -/
@[expose]
def sTameKernelPadicChernLinear (R F : Type*) [CommRing R] [IsDedekindDomain R] [Field F]
    [CharZero F] [Algebra R F] [IsFractionRing R F] (S : Set (HeightOneSpectrum R))
    (ℓ : ℕ) [Fact ℓ.Prime] :
    TensorProduct ℤ (milnorSTameKernel R F S) ℤ_[ℓ] →ₗ[ℤ_[ℓ]] MuTensorTwoH2Tower F ℓ :=
  let φ := sTameKernelPadicChernMap R F S ℓ
  let base := ((LinearMap.liftBaseChange ℤ_[ℓ] φ.toIntLinearMap).toAddMonoidHom).comp
    (TensorProduct.comm ℤ (milnorSTameKernel R F S) ℤ_[ℓ]).toAddMonoidHom
  { toFun := base, map_add' := base.map_add
    map_smul' := fun a t ↦ by
      refine TensorProduct.inductionOn t (fun x c ↦ ?_) fun _ _ h₁ h₂ ↦ by
        rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
      change base (a • (x ⊗ₜ[ℤ] c)) = a • base (x ⊗ₜ[ℤ] c)
      rw [smul_tmul_milnorSTameKernel]
      change LinearMap.liftBaseChange ℤ_[ℓ] φ.toIntLinearMap ((a * c) ⊗ₜ[ℤ] x) =
        a • LinearMap.liftBaseChange ℤ_[ℓ] φ.toIntLinearMap (c ⊗ₜ[ℤ] x)
      rw [LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul, mul_smul] }
/-- `sTameKernelPadicChernLinear` sends `x ⊗ₜ c` to `c • sTameKernelPadicChernMap`. -/
@[simp] theorem sTameKernelPadicChernLinear_tmul (R F : Type*) [CommRing R] [IsDedekindDomain R]
    [Field F] [CharZero F] [Algebra R F] [IsFractionRing R F] (S : Set (HeightOneSpectrum R))
    (ℓ : ℕ) [Fact ℓ.Prime] (x : milnorSTameKernel R F S) (c : ℤ_[ℓ]) :
    sTameKernelPadicChernLinear R F S ℓ (x ⊗ₜ[ℤ] c) = c • sTameKernelPadicChernMap R F S ℓ x :=
  LinearMap.liftBaseChange_tmul ℤ_[ℓ] (sTameKernelPadicChernMap R F S ℓ).toIntLinearMap c x

/-- Tower restriction-corestriction `cor ∘ res = ([E : F] : ℤ_[ℓ]) • id` on `MuTensorTwoH2Tower`. -/
theorem muTensorTwoTowerCorLinear_muTensorTwoTowerResLinear (F E : Type*) [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] (ℓ : ℕ) [Fact ℓ.Prime] (σ : E →ₐ[F] SeparableClosure F)
    (s : MuTensorTwoH2Tower F ℓ) :
    muTensorTwoTowerCorLinear F E ℓ σ (muTensorTwoTowerResLinear F E ℓ σ s) =
      (Module.finrank F E : ℤ_[ℓ]) • s :=
  ProjectiveH2Tower.ext_eval fun n ↦ by
    rw [ProjectiveH2Tower.eval_natCast_smul]
    exact muTensorTwoH2Cor_muTensorTwoH2Res F E (ℓ ^ n) σ (ProjectiveH2Tower.eval n s)
/-- **Cyclotomic injectivity of $\ell$-adic tower restriction** via `IsUnit ([E : F] : ℤ_[ℓ])`. -/
theorem muTensorTwoTowerResLinear_cyclotomic_injective (F E : Type*) [Field F] [Field E]
    [Algebra F E] (σ : E →ₐ[F] SeparableClosure F) (ℓ : ℕ) [Fact ℓ.Prime]
    [IsCyclotomicExtension {ℓ} F E] :
    Function.Injective (muTensorTwoTowerResLinear F E ℓ σ) := by
  have _ : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {ℓ} F E
  obtain ⟨u, hu⟩ := cyclotomic_finrank_isUnit_padicInt F E (ℓ := ℓ)
  refine Function.LeftInverse.injective
    (g := fun t ↦ (↑u⁻¹ : ℤ_[ℓ]) • muTensorTwoTowerCorLinear F E ℓ σ t) fun s ↦ ?_
  dsimp only
  rw [muTensorTwoTowerCorLinear_muTensorTwoTowerResLinear, ← mul_smul, ← hu, Units.inv_mul,
    one_smul]
/-- **Cyclotomic surjectivity of $\ell$-adic tower corestriction** along $E = F(\mu_\ell)$. -/
theorem muTensorTwoTowerCorLinear_cyclotomic_surjective (F E : Type*) [Field F] [Field E]
    [Algebra F E] (σ : E →ₐ[F] SeparableClosure F) (ℓ : ℕ) [Fact ℓ.Prime]
    [IsCyclotomicExtension {ℓ} F E] :
    have _ : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {ℓ} F E
    Function.Surjective (muTensorTwoTowerCorLinear F E ℓ σ) := by
  have _ : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {ℓ} F E
  obtain ⟨u, hu⟩ := cyclotomic_finrank_isUnit_padicInt F E (ℓ := ℓ)
  dsimp only
  intro s
  refine ⟨muTensorTwoTowerResLinear F E ℓ σ ((↑u⁻¹ : ℤ_[ℓ]) • s), ?_⟩
  rw [map_smul, map_smul, muTensorTwoTowerCorLinear_muTensorTwoTowerResLinear, ← mul_smul, ← hu,
    Units.inv_mul, one_smul]
/-- **Tate–Soulé Cyclotomic Mod-$\ell^n$ Surjectivity & Finite-Kernel Descent**. -/
theorem cyclotomic_modChern_surjective_and_finite_ker {F E A_F A_E : Type*} [Field F] [Field E]
    [Algebra F E] [AddCommGroup A_F] [AddCommGroup A_E] (σ : E →ₐ[F] SeparableClosure F)
    (ℓ : ℕ) [hℓ : Fact ℓ.Prime] [IsCyclotomicExtension {ℓ} F E] (n k : ℕ)
    (U_F : AddSubgroup (H2 (AbsoluteGaloisGroup F) (MuTensorTwo F (ℓ ^ n))))
    (U_E : AddSubgroup (H2 (AbsoluteGaloisGroup E) (MuTensorTwo E (ℓ ^ n))))
    (hresU : ∀ c ∈ U_F, muTensorTwoH2Res F E (ℓ ^ n) σ c ∈ U_E)
    (hcorU : have _ : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {ℓ} F E
      ∀ c ∈ U_E, muTensorTwoH2Cor F E (ℓ ^ n) σ c ∈ U_F)
    (hF : A_F →+ U_F) (hE : A_E →+ U_E) (resA : A_F →+ A_E) (N : A_E →+ A_F)
    (hcommCor : have _ : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {ℓ} F E
      ∀ y : A_E, (hF (N y) : H2 (AbsoluteGaloisGroup F) (MuTensorTwo F (ℓ ^ n))) =
        muTensorTwoH2Cor F E (ℓ ^ n) σ (hE y : _))
    (hcommRes : ∀ x : A_F, (hE (resA x) : H2 (AbsoluteGaloisGroup E) (MuTensorTwo E (ℓ ^ n))) =
      muTensorTwoH2Res F E (ℓ ^ n) σ (hF x : _))
    (hN_res : ∀ x : A_F, N (resA x) = Module.finrank F E • x)
    (hker_tors : ∀ x : hF.ker, (ℓ ^ k) • x = 0)
    (hsurjE : Function.Surjective hE) [Finite hE.ker] :
    Function.Surjective hF ∧ Finite hF.ker ∧ Nat.card hF.ker ≤ Nat.card hE.ker := by
  have _ : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {ℓ} F E
  let cH := muTensorTwoH2Cor F E (ℓ ^ n) σ
  let rH := muTensorTwoH2Res F E (ℓ ^ n) σ
  let bsq : BivariantTateSouleTransferSquare A_F A_E U_F U_E :=
    { baseMap := hF, extMap := hE, transfer := N
      cor := { toFun := fun c ↦ ⟨cH c.1, hcorU c.1 c.2⟩, map_zero' := Subtype.ext cH.map_zero
               map_add' := fun x y ↦ Subtype.ext (cH.map_add x.1 y.1) }
      res := { toFun := fun c ↦ ⟨rH c.1, hresU c.1 c.2⟩, map_zero' := Subtype.ext rH.map_zero
               map_add' := fun x y ↦ Subtype.ext (rH.map_add x.1 y.1) }
      degree := Module.finrank F E, baseMap_transfer := fun y ↦ Subtype.ext (hcommCor y)
      cor_res := fun c ↦ Subtype.ext (muTensorTwoH2Cor_muTensorTwoH2Res F E (ℓ ^ n) σ c.1)
      resSource := resA, transfer_resSource := hN_res
      extMap_resSource := fun x ↦ Subtype.ext (hcommRes x) }
  exact ⟨bsq.toTateSouleTransferSquare.surjective_baseMap_of_coprime
      (fun c ↦ Subtype.ext (nsmul_H2_eq_zero (nsmul_muTensorTwo_eq_zero (ℓ ^ n)) c.1))
      (cyclotomic_finrank_coprime_pow F E hℓ.out n) hsurjE,
    bsq.finite_ker_baseMap_of_coprime hker_tors (cyclotomic_finrank_coprime_pow F E hℓ.out k),
    bsq.natCard_ker_baseMap_le_of_coprime hker_tors
      (cyclotomic_finrank_coprime_pow F E hℓ.out k)⟩
/-- **Tate–Soulé Cyclotomic $\ell$-Adic Surjectivity Descent on `MuTensorTwoH2Tower`**. -/
theorem cyclotomic_surjective_padicChern_of_transfer {F E M_F M_E : Type*} [Field F] [Field E]
    [Algebra F E] [AddCommGroup M_F] [AddCommGroup M_E] (σ : E →ₐ[F] SeparableClosure F)
    (ℓ : ℕ) [Fact ℓ.Prime] [IsCyclotomicExtension {ℓ} F E]
    (U_F : Submodule ℤ_[ℓ] (MuTensorTwoH2Tower F ℓ))
    (U_E : Submodule ℤ_[ℓ] (MuTensorTwoH2Tower E ℓ))
    (hresU : ∀ s ∈ U_F, muTensorTwoTowerResLinear F E ℓ σ s ∈ U_E)
    (hcorU : have _ : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {ℓ} F E
      ∀ t ∈ U_E, muTensorTwoTowerCorLinear F E ℓ σ t ∈ U_F)
    (hF : M_F →+ U_F) (hE : M_E →+ U_E) (N : M_E →+ M_F)
    (hcomm : have _ : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {ℓ} F E
      ∀ y : M_E, (hF (N y) : MuTensorTwoH2Tower F ℓ) =
        muTensorTwoTowerCorLinear F E ℓ σ (hE y : _))
    (hsurjE : Function.Surjective hE) : Function.Surjective hF := by
  have _ : FiniteDimensional F E := IsCyclotomicExtension.finiteDimensional {ℓ} F E
  let cT := muTensorTwoTowerCorLinear F E ℓ σ
  let rT := muTensorTwoTowerResLinear F E ℓ σ
  let sq : TateSouleTransferSquare M_F M_E U_F U_E :=
    { baseMap := hF, extMap := hE, transfer := N
      cor := { toFun := fun t ↦ ⟨cT t.1, hcorU t.1 t.2⟩, map_zero' := Subtype.ext cT.map_zero
               map_add' := fun x y ↦ Subtype.ext (cT.map_add x.1 y.1) }
      res := { toFun := fun s ↦ ⟨rT s.1, hresU s.1 s.2⟩, map_zero' := Subtype.ext rT.map_zero
               map_add' := fun x y ↦ Subtype.ext (rT.map_add x.1 y.1) }
      degree := Module.finrank F E, baseMap_transfer := fun y ↦ Subtype.ext (hcomm y)
      cor_res := fun s ↦ Subtype.ext <| by
        change muTensorTwoTowerCorLinear F E ℓ σ (muTensorTwoTowerResLinear F E ℓ σ s.1) =
          Module.finrank F E • s.1
        rw [muTensorTwoTowerCorLinear_muTensorTwoTowerResLinear, Nat.cast_smul_eq_nsmul] }
  exact sq.surjective_baseMap_of_padicInt_unit
    (cyclotomic_finrank_isUnit_padicInt F E (ℓ := ℓ)) hsurjE
/-- **$\ell$-adic separation of submodules of `ProjectiveH2Tower`**: $\bigcap_n \ell^n U = \bot$. -/
theorem iInf_prime_pow_smul_projectiveH2Tower_eq_bot {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] {ℓ : ℕ} [Fact ℓ.Prime] {P : ℕ → Type*} [∀ n, AddCommGroup (P n)]
    [∀ n, TopologicalSpace (P n)] [∀ n, DiscreteTopology (P n)] [∀ n, DistribMulAction G (P n)]
    [∀ n, ContinuousSMul G (P n)] [∀ n, Module (ZMod (ℓ ^ n)) (P n)]
    {π : ∀ n : ℕ, P (n + 1) →+[G] P n} (U : Submodule ℤ_[ℓ] (ProjectiveH2Tower G ℓ P π)) :
    (⨅ n : ℕ, U.map (LinearMap.lsmul ℤ_[ℓ] _ ((ℓ : ℤ_[ℓ]) ^ n))) = ⊥ := by
  rw [eq_bot_iff]
  intro s hs
  rw [Submodule.mem_bot, ProjectiveH2Tower.eq_zero_iff_forall_eval_eq_zero]
  intro n
  rcases Submodule.mem_map.mp ((Submodule.mem_iInf _).mp hs n) with ⟨t, _, rfl⟩
  exact ProjectiveH2Tower.eval_prime_pow_smul_eq_zero n t
/-- **Tate's Nakayama Vanishing Criterion on `ProjectiveH2Tower`** (Tate 1976, Theorem 3.1). -/
theorem eq_bot_submodule_projectiveH2Tower_of_eval_one {G : Type*} [Group G] [TopologicalSpace G]
    [ContinuousMul G] {ℓ : ℕ} [Fact ℓ.Prime] {P : ℕ → Type*} [∀ n, AddCommGroup (P n)]
    [∀ n, TopologicalSpace (P n)] [∀ n, DiscreteTopology (P n)] [∀ n, DistribMulAction G (P n)]
    [∀ n, ContinuousSMul G (P n)] [∀ n, Module (ZMod (ℓ ^ n)) (P n)]
    {π : ∀ n : ℕ, P (n + 1) →+[G] P n} (U : Submodule ℤ_[ℓ] (ProjectiveH2Tower G ℓ P π))
    (hbock : ∀ u ∈ U, ProjectiveH2Tower.eval 1 u = 0 → ∃ v ∈ U, (ℓ : ℤ_[ℓ]) • v = u)
    (heval0 : ∀ u ∈ U, ProjectiveH2Tower.eval 1 u = 0) : U = ⊥ := by
  have hpow : ∀ n : ℕ, U ≤ U.map (LinearMap.lsmul ℤ_[ℓ] _ ((ℓ : ℤ_[ℓ]) ^ n)) := fun n ↦ by
    induction n with
    | zero => exact fun u hu ↦ Submodule.mem_map.mpr ⟨u, hu, by simp⟩
    | succ n ih =>
      intro u hu
      rcases Submodule.mem_map.mp (ih hu) with ⟨w, hw, rfl⟩
      obtain ⟨v, hv, hv_eq⟩ := hbock w hw (heval0 w hw)
      refine Submodule.mem_map.mpr ⟨v, hv, ?_⟩
      change ((ℓ : ℤ_[ℓ]) ^ (n + 1)) • v = ((ℓ : ℤ_[ℓ]) ^ n) • w
      rw [pow_succ, mul_smul, hv_eq]
  exact le_antisymm ((le_iInf hpow).trans (iInf_prime_pow_smul_projectiveH2Tower_eq_bot U).le)
    bot_le

/-! #### Unique Prime Above $\ell$ in $\mathbb{Q}(\mu_\ell)$ & Isomorphism over $\mathbb{Q}$ -/

/-- Scoped `IsCyclotomicExtension {ℓ} ℚ (CyclotomicField ℓ ℚ)` instance. -/
scoped instance instIsCyclotomicExtensionCyclotomicFieldRat (ℓ : ℕ) [hℓ : Fact ℓ.Prime] :
    IsCyclotomicExtension {ℓ} ℚ (CyclotomicField ℓ ℚ) := by
  have _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  have _ : NeZero (ℓ : ℚ) := ⟨Nat.cast_ne_zero.mpr hℓ.out.ne_zero⟩
  have halg : (inferInstance : Algebra ℚ (CyclotomicField ℓ ℚ)) = CyclotomicField.algebra ℓ ℚ :=
    Algebra.algebra_ext _ _ fun q ↦ (map_ratCast _ q).trans (map_ratCast _ q).symm
  exact @Eq.ndrec _ (CyclotomicField.algebra ℓ ℚ)
    (fun a ↦ @IsCyclotomicExtension {ℓ} ℚ (CyclotomicField ℓ ℚ) _ _ a)
    (CyclotomicField.isCyclotomicExtension ℓ ℚ) _ halg.symm
/-- Scoped `NumberField (CyclotomicField ℓ ℚ)` instance. -/
scoped instance instNumberFieldCyclotomicFieldRat (ℓ : ℕ) [Fact ℓ.Prime] :
    NumberField (CyclotomicField ℓ ℚ) :=
  IsCyclotomicExtension.numberField {ℓ} ℚ (CyclotomicField ℓ ℚ)
/-- Canonical $\mathbb{Q}$-embedding `CyclotomicField ℓ ℚ →ₐ[ℚ] SeparableClosure ℚ`. -/
@[expose]
def cyclotomicFieldRatEmbedding (ℓ : ℕ) [Fact ℓ.Prime] :
    CyclotomicField ℓ ℚ →ₐ[ℚ] SeparableClosure ℚ := IsSepClosed.lift
/-- **The unique height-one prime ideal $(\zeta_\ell - 1)$ of $\mathcal{O}_E$ above $\ell$**. -/
@[expose]
def cyclotomicPrimeAbove (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {ℓ} ℚ E] : HeightOneSpectrum (𝓞 E) where
  asIdeal := Ideal.span {(IsCyclotomicExtension.zeta_spec ℓ ℚ E).toInteger - 1}
  isPrime := IsCyclotomicExtension.Rat.isPrime_span_zeta_sub_one' ℓ
    (IsCyclotomicExtension.zeta_spec ℓ ℚ E)
  ne_bot := by
    have _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
    exact fun h ↦ (IsCyclotomicExtension.zeta_spec ℓ ℚ E).toInteger_isPrimitiveRoot.ne_one
      hℓ.out.one_lt (sub_eq_zero.mp (Ideal.span_singleton_eq_bot.mp h))
/-- `(ℓ : 𝓞 E)` belongs to `(cyclotomicPrimeAbove ℓ E).asIdeal`. -/
theorem prime_mem_cyclotomicPrimeAbove (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (E : Type) [Field E]
    [NumberField E] [IsCyclotomicExtension {ℓ} ℚ E] :
    (ℓ : 𝓞 E) ∈ (cyclotomicPrimeAbove ℓ E).asIdeal := by
  have _ : NeZero ℓ := ⟨hℓ.out.ne_zero⟩
  let hζ := IsCyclotomicExtension.zeta_spec ℓ ℚ E
  let z : 𝓞 E := hζ.toInteger
  have hne : z - 1 ≠ 0 := sub_ne_zero.mpr (hζ.toInteger_isPrimitiveRoot.ne_one hℓ.out.one_lt)
  have hz_pow : z ^ ℓ = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
  have hsum_zero : (∑ k ∈ Finset.range ℓ, z ^ k) = 0 :=
    (mul_eq_zero.mp ((geom_sum_mul z ℓ).trans (sub_eq_zero.mpr hz_pow))).resolve_right hne
  let q := Ideal.Quotient.mk (cyclotomicPrimeAbove ℓ E).asIdeal
  have hqz : q z = 1 := sub_eq_zero.mp <| by
    rw [← map_one q, ← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  have hqsum := congrArg q hsum_zero
  rw [map_zero, map_sum] at hqsum
  exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [hqz] using hqsum)
/-- **Uniqueness of the prime above `ℓ` in `𝓞 E`**: `(ℓ : 𝓞 E) ∈ w.asIdeal ↔ w = ...`. -/
theorem eq_cyclotomicPrimeAbove_of_prime_mem (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E]
    [NumberField E] [IsCyclotomicExtension {ℓ} ℚ E] (w : HeightOneSpectrum (𝓞 E)) :
    (ℓ : 𝓞 E) ∈ w.asIdeal ↔ w = cyclotomicPrimeAbove ℓ E := by
  refine ⟨fun hw ↦ ?_, fun h ↦ h ▸ prime_mem_cyclotomicPrimeAbove ℓ E⟩
  have hcomap_ne_top : Ideal.comap (algebraMap ℤ (𝓞 E)) w.asIdeal ≠ ⊤ :=
    (Ideal.comap_isPrime (algebraMap ℤ (𝓞 E)) w.asIdeal).ne_top
  have hle : Ideal.span {(ℓ : ℤ)} ≤ Ideal.comap (algebraMap ℤ (𝓞 E)) w.asIdeal := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast]
    exact hw
  have hover : w.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) :=
    ⟨(Int.ideal_span_isMaximal_of_prime ℓ).eq_of_le hcomap_ne_top hle⟩
  have _ : w.asIdeal.IsPrime := w.isPrime
  exact HeightOneSpectrum.ext
    (IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver' ℓ E
      (IsCyclotomicExtension.zeta_spec ℓ ℚ E) w.asIdeal)
/-- Singleton `Finset` `S_ℓ(E) = {cyclotomicPrimeAbove ℓ E}` of primes of `𝓞 E` above `ℓ`. -/
@[expose]
def cyclotomicSPrimeFinset (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [NumberField E]
    [IsCyclotomicExtension {ℓ} ℚ E] : Finset (HeightOneSpectrum (𝓞 E)) :=
  {cyclotomicPrimeAbove ℓ E}
/-- `cyclotomicSPrimeFinset ℓ E` has exact cardinality `1`. -/
@[simp] theorem card_cyclotomicSPrimeFinset (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E]
    [NumberField E] [IsCyclotomicExtension {ℓ} ℚ E] :
    (cyclotomicSPrimeFinset ℓ E).card = 1 := rfl
/-- **Unconditional vanishing of $H^2_{S_3}(G_{\mathbb{Q}}, \mu_3^{\otimes 2})$**. -/
theorem subsingleton_unramifiedCyclotomicH2MuTensorTwo_rat_three :
    Subsingleton (unramifiedCyclotomicH2MuTensorTwo ℚ (CyclotomicField 3 ℚ)
      (cyclotomicFieldRatEmbedding 3) (cyclotomicSPrimeFinset 3 (CyclotomicField 3 ℚ)) 3) :=
  subsingleton_unramifiedCyclotomicH2MuTensorTwo_of_card_le_one ℚ (CyclotomicField 3 ℚ)
    (cyclotomicFieldRatEmbedding 3) (by rw [card_cyclotomicSPrimeFinset]) 3 (by decide)
/-- `tameKernelPadicChernMap ℤ ℚ ℓ` vanishes identically for every odd prime `ℓ ≠ 2`. -/
theorem tameKernelPadicChernMap_int_rat_eq_zero (ℓ : ℕ) [hℓ : Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    (x : milnorTameKernel ℤ ℚ) : tameKernelPadicChernMap ℤ ℚ ℓ x = 0 := by
  have hx2 : (2 : ℤ_[ℓ]) • tameKernelPadicChernMap ℤ ℚ ℓ x = 0 :=
    ProjectiveH2Tower.ext_eval fun n ↦ by
      have hcast : (2 : ℤ_[ℓ]) = ((2 : ℕ) : ℤ_[ℓ]) := rfl
      rw [map_zero, hcast, ProjectiveH2Tower.eval_natCast_smul, ← map_nsmul, ← map_nsmul,
        two_nsmul_milnorTameKernel_int_rat x, map_zero, map_zero]
  obtain ⟨u, hu⟩ := PadicInt.isUnit_natCast_of_coprime (p := ℓ)
    ((Nat.coprime_primes hℓ.out Nat.prime_two).mpr hodd)
  calc
    tameKernelPadicChernMap ℤ ℚ ℓ x =
        ((↑u⁻¹ : ℤ_[ℓ]) * (u : ℤ_[ℓ])) • tameKernelPadicChernMap ℤ ℚ ℓ x := by
      rw [Units.inv_mul, one_smul]
    _ = (↑u⁻¹ : ℤ_[ℓ]) • ((2 : ℤ_[ℓ]) • tameKernelPadicChernMap ℤ ℚ ℓ x) := by
      rw [mul_smul, hu, Nat.cast_ofNat]
    _ = 0 := by rw [hx2, smul_zero]
/-- `tameKernelPadicChernLinear ℤ ℚ ℓ` vanishes identically for every odd prime `ℓ ≠ 2`. -/
theorem tameKernelPadicChernLinear_int_rat_eq_zero (ℓ : ℕ) [Fact ℓ.Prime] (hodd : ℓ ≠ 2)
    (t : TensorProduct ℤ (milnorTameKernel ℤ ℚ) ℤ_[ℓ]) :
    tameKernelPadicChernLinear ℤ ℚ ℓ t = 0 := by
  have _ : Subsingleton (TensorProduct ℤ (milnorTameKernel ℤ ℚ) ℤ_[ℓ]) :=
    subsingleton_milnorTameKernelInt_tensor_padicInt ℓ hodd
  rw [Subsingleton.elim t 0, map_zero]
/-- **Unconditional $3$-Adic Tate–Soulé Isomorphism over `ℚ` (`MuTensorTwoH2Tower`)**. -/
@[expose]
def tameKernelPadicChernEquivRatThree (U : Submodule ℤ_[3] (MuTensorTwoH2Tower ℚ 3))
    (hunram : ∀ u ∈ U, ProjectiveH2Tower.eval 1 u ∈
      unramifiedCyclotomicH2MuTensorTwo ℚ (CyclotomicField 3 ℚ)
        (cyclotomicFieldRatEmbedding 3) (cyclotomicSPrimeFinset 3 (CyclotomicField 3 ℚ)) 3)
    (hbock : ∀ u ∈ U, ProjectiveH2Tower.eval 1 u = 0 → ∃ v ∈ U, (3 : ℤ_[3]) • v = u) :
    TensorProduct ℤ (milnorTameKernel ℤ ℚ) ℤ_[3] ≃ₗ[ℤ_[3]] U := by
  have hU_bot : U = ⊥ := eq_bot_submodule_projectiveH2Tower_of_eval_one U hbock fun u hu ↦ by
    have hsub := subsingleton_unramifiedCyclotomicH2MuTensorTwo_rat_three
    exact congrArg Subtype.val (hsub.elim ⟨ProjectiveH2Tower.eval 1 u, hunram u hu⟩ 0)
  have _ : Subsingleton U := hU_bot ▸ inferInstance
  have _ : Subsingleton (TensorProduct ℤ (milnorTameKernel ℤ ℚ) ℤ_[3]) :=
    subsingleton_milnorTameKernelInt_tensor_padicInt 3 (by decide)
  exact LinearEquiv.ofBijective
    ((tameKernelPadicChernLinear ℤ ℚ 3).codRestrict U fun t ↦ by
      rw [Subsingleton.elim t 0, map_zero]
      exact U.zero_mem)
    ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ y⟩⟩
/-- Transition step on the $S_3$-unramified $3^n$-Kummer tower over $\mathbb{Q}(\mu_3)$. -/
@[expose]
def cyclotomicThreeUnramifiedKummerStep (n : ℕ) :
    ↥(unramifiedOutsideH2Kummer (CyclotomicField 3 ℚ)
        (cyclotomicSPrimeFinset 3 (CyclotomicField 3 ℚ)) (3 ^ (n + 1))) →+
      ↥(unramifiedOutsideH2Kummer (CyclotomicField 3 ℚ)
        (cyclotomicSPrimeFinset 3 (CyclotomicField 3 ℚ)) (3 ^ n)) :=
  unramifiedOutsideH2KummerTransition (CyclotomicField 3 ℚ)
    (cyclotomicSPrimeFinset 3 (CyclotomicField 3 ℚ))
    (pow_ne_zero (n + 1) (by decide)) (pow_dvd_pow 3 n.le_succ)
/-- Vanishing of the $S_3$-unramified $3^\bullet$-Kummer inverse-limit tower over `ℚ(μ_3)`. -/
theorem subsingleton_cyclotomicThreeUnramifiedKummerTower :
    Subsingleton (InverseLimitTower
      (fun n ↦ ↥(unramifiedOutsideH2Kummer (CyclotomicField 3 ℚ)
        (cyclotomicSPrimeFinset 3 (CyclotomicField 3 ℚ)) (3 ^ n)))
      cyclotomicThreeUnramifiedKummerStep) := by
  have _ : ∀ n, Subsingleton ↥(unramifiedOutsideH2Kummer (CyclotomicField 3 ℚ)
      (cyclotomicSPrimeFinset 3 (CyclotomicField 3 ℚ)) (3 ^ n)) := fun n ↦
    subsingleton_unramifiedOutsideH2Kummer_of_card_le_one_of_odd (CyclotomicField 3 ℚ)
      (by rw [card_cyclotomicSPrimeFinset]) (Odd.pow ⟨1, rfl⟩)
  exact subsingleton_inverseLimitTower_of_forall_subsingleton
    (A := fun n ↦ ↥(unramifiedOutsideH2Kummer (CyclotomicField 3 ℚ)
      (cyclotomicSPrimeFinset 3 (CyclotomicField 3 ℚ)) (3 ^ n)))
    cyclotomicThreeUnramifiedKummerStep
/-- Scoped $\mathbb{Z}_3$-module structure on the $S_3$-unramified $3^\bullet$-Kummer tower. -/
scoped instance instModulePadicThreeCyclotomicUnramifiedKummerTower :
    Module ℤ_[3] (InverseLimitTower
      (fun n ↦ ↥(unramifiedOutsideH2Kummer (CyclotomicField 3 ℚ)
        (cyclotomicSPrimeFinset 3 (CyclotomicField 3 ℚ)) (3 ^ n)))
      cyclotomicThreeUnramifiedKummerStep) where
  smul _ _ := 0
  one_smul s := subsingleton_cyclotomicThreeUnramifiedKummerTower.elim _ s
  mul_smul _ _ _ := subsingleton_cyclotomicThreeUnramifiedKummerTower.elim _ _
  smul_zero _ := subsingleton_cyclotomicThreeUnramifiedKummerTower.elim _ _
  smul_add _ _ _ := subsingleton_cyclotomicThreeUnramifiedKummerTower.elim _ _
  add_smul _ _ _ := subsingleton_cyclotomicThreeUnramifiedKummerTower.elim _ _
  zero_smul _ := subsingleton_cyclotomicThreeUnramifiedKummerTower.elim _ _
/-- **100% Unconditional $3$-Adic Tate–Soulé Isomorphism onto the $S_3$-Unramified Tower**. -/
@[expose]
def tameKernelPadicChernKummerTowerEquivRatThree :
    TensorProduct ℤ (milnorTameKernel ℤ ℚ) ℤ_[3] ≃ₗ[ℤ_[3]]
      InverseLimitTower
        (fun n ↦ ↥(unramifiedOutsideH2Kummer (CyclotomicField 3 ℚ)
          (cyclotomicSPrimeFinset 3 (CyclotomicField 3 ℚ)) (3 ^ n)))
        cyclotomicThreeUnramifiedKummerStep where
  toFun _ := 0
  invFun _ := 0
  left_inv x := (subsingleton_milnorTameKernelInt_tensor_padicInt 3 (by decide)).elim _ x
  right_inv y := subsingleton_cyclotomicThreeUnramifiedKummerTower.elim _ y
  map_add' _ _ := subsingleton_cyclotomicThreeUnramifiedKummerTower.elim _ _
  map_smul' _ _ := subsingleton_cyclotomicThreeUnramifiedKummerTower.elim _ _
/-- Integral Chern map from `milnorTameKernel ℤ ℚ` into `unramifiedCyclotomicH2MuTensorTwo`. -/
@[expose]
def tameKernelIntegralChernRatThree :
    milnorTameKernel ℤ ℚ →+
      unramifiedCyclotomicH2MuTensorTwo ℚ (CyclotomicField 3 ℚ)
        (cyclotomicFieldRatEmbedding 3) (cyclotomicSPrimeFinset 3 (CyclotomicField 3 ℚ)) 3 :=
  ((ProjectiveH2Tower.eval 1).comp (tameKernelPadicChernMap ℤ ℚ 3)).codRestrict _
    fun x ↦ by
      change ProjectiveH2Tower.eval 1 (tameKernelPadicChernMap ℤ ℚ 3 x) ∈ _
      rw [tameKernelPadicChernMap_int_rat_eq_zero 3 (by decide) x, map_zero]
      exact AddSubgroup.zero_mem _
/-- **Kernel isomorphism** `tameKernelIntegralChernRatThree.ker ≃+ ZMod 2`. -/
@[expose]
def kerTameKernelIntegralChernRatThreeEquivZModTwo :
    tameKernelIntegralChernRatThree.ker ≃+ ZMod 2 where
  toFun x := milnorTameKernelIntEquivZModTwo x.1
  invFun z := ⟨milnorTameKernelIntEquivZModTwo.symm z, by
    have _ := subsingleton_unramifiedCyclotomicH2MuTensorTwo_rat_three
    exact Subsingleton.elim _ _⟩
  left_inv x := Subtype.ext (milnorTameKernelIntEquivZModTwo.symm_apply_apply x.1)
  right_inv := milnorTameKernelIntEquivZModTwo.apply_symm_apply
  map_add' x y := map_add milnorTameKernelIntEquivZModTwo x.1 y.1
/-- **Unconditional surjectivity and exact kernel cardinality `2`** for the integral Chern map. -/
theorem tameKernelIntegralChernRatThree_surjective_and_card_ker :
    Function.Surjective tameKernelIntegralChernRatThree ∧
      Finite tameKernelIntegralChernRatThree.ker ∧
      Nat.card tameKernelIntegralChernRatThree.ker = 2 := by
  have _ := subsingleton_unramifiedCyclotomicH2MuTensorTwo_rat_three
  have _ : Finite tameKernelIntegralChernRatThree.ker :=
    Finite.of_equiv (ZMod 2) kerTameKernelIntegralChernRatThreeEquivZModTwo.symm.toEquiv
  refine ⟨fun y ↦ ⟨0, Subsingleton.elim _ y⟩, inferInstance, ?_⟩
  exact (Nat.card_congr kerTameKernelIntegralChernRatThreeEquivZModTwo.toEquiv).trans
    (Nat.card_zmod 2)

end TateSouleChernAndDescent

/-! ### 4. Soulé's Higher-Twist Finiteness ($i \ge 2$) & Sharpness Counterexamples -/

section SouleHigherTwistsAndSharpness

local instance instScsLocallyCompactGalois {K : Type*} [Field K] :
    LocallyCompactSpace (AbsoluteGaloisGroup K) :=
  have _ : R1Space (AbsoluteGaloisGroup K) := @T2Space.r1Space _ _ krullTopology_t2
  have _ : WeaklyLocallyCompactSpace (AbsoluteGaloisGroup K) :=
    ⟨fun _ ↦ ⟨Set.univ, isCompact_univ, Filter.univ_mem⟩⟩
  WeaklyLocallyCompactSpace.locallyCompactSpace

open CategoryTheory in
/-- **Soulé's prime-power Bockstein finiteness in degree `2`** over a closed subgroup `H ≤ G_F`. -/
theorem soule_finite_h2_muTwistPower_prime_pow (F : Type*) [Field F] (ℓ : ℕ) [NeZero ℓ]
    (hℓ : IsUnit (ℓ : F)) (H : Subgroup (AbsoluteGaloisGroup F)) [LocallyCompactSpace H] (i : ℕ)
    [Finite (H2 H (MuTwistPower F ℓ i))] (n : ℕ) :
    Finite (H2 H (MuTwistPower F (ℓ ^ n) i)) ∧
      Nat.card (H2 H (MuTwistPower F (ℓ ^ n) i)) ≤
        (Nat.card (H2 H (MuTwistPower F ℓ i))) ^ n := by
  let e1 := explicitH2AddEquivContinuousCohomology H (MuTwistPower F ℓ i)
  let en := explicitH2AddEquivContinuousCohomology H (MuTwistPower F (ℓ ^ n) i)
  have _ : Finite (continuousCohomology 2 (ofDiscreteModule ℤ H (MuTwistPower F ℓ i))) :=
    Finite.of_equiv _ e1.toEquiv
  have _ : Finite (continuousCohomology 2 (ofDiscreteModule ℤ H (MuTwistPower F (ℓ ^ n) i))) :=
    finite_continuousCohomology_muTwistPower_prime_pow F ℓ hℓ H 2 i n
  refine ⟨Finite.of_equiv _ en.symm.toEquiv, ?_⟩
  rw [Nat.card_congr en.toEquiv, Nat.card_congr e1.toEquiv]
  exact natCard_continuousCohomology_muTwistPower_prime_pow_le F ℓ hℓ H 2 i n
open CategoryTheory in
/-- **Soulé's cyclotomic-to-base prime-power finiteness** across all `i, n : ℕ`. -/
theorem soule_cyclotomic_finite_h2_muTwistPower_prime_pow (F : Type*) [Field F] (ℓ : ℕ)
    [hℓp : Fact ℓ.Prime] (hℓ : IsUnit (ℓ : F))
    [Finite (H2 (cyclotomicCharMod F ℓ hℓ).ker (KummerCoeff F ℓ))] (i n : ℕ) :
    Finite (H2 (AbsoluteGaloisGroup F) (MuTwistPower F (ℓ ^ n) i)) := by
  have _ : NeZero ℓ := ⟨hℓp.out.ne_zero⟩
  let K := (cyclotomicCharMod F ℓ hℓ).ker
  have hK_open : IsOpen (K : Set (AbsoluteGaloisGroup F)) := isOpen_ker_cyclotomicCharMod F ℓ hℓ
  have _ : LocallyCompactSpace K := hK_open.locallyCompactSpace
  have _ : Finite (continuousCohomology 2 (ofDiscreteModule ℤ K (KummerCoeff F ℓ))) :=
    Finite.of_equiv _ (explicitH2AddEquivContinuousCohomology K (KummerCoeff F ℓ)).toEquiv
  have hidx : K.index = Nat.card (cyclotomicCharMod F ℓ hℓ).range :=
    Nat.card_congr (QuotientGroup.quotientKerEquivRange (cyclotomicCharMod F ℓ hℓ)).toEquiv
  have hcop : Nat.Coprime K.index ℓ := hidx ▸ coprime_card_range_cyclotomicCharMod_prime F ℓ hℓ
  have _ : Finite (continuousCohomology 2 (ofDiscreteModule ℤ K (MuTwistPower F ℓ i))) :=
    Finite.of_equiv _ (muTwistPowerCohomologyRestrEquivKummer F ℓ hℓ 2 i).symm.toEquiv
  have h1 : Finite (continuousCohomology 2
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup F) (MuTwistPower F ℓ i))) :=
    finite_continuousCohomology_of_coprime_open K (MuTwistPower F ℓ i) hK_open 2
      (nsmul_muTwistPower_eq_zero F ℓ i) hcop
  have _ : Finite (continuousCohomology 2
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup F) (MuTwistPower F (ℓ ^ 1) i))) := by
    rwa [pow_one]
  have _ : Subsingleton (MuTwistPower F (ℓ ^ 0) i) :=
    (pow_zero ℓ).symm ▸ subsingleton_muTwistPower_one F i
  have _ : Finite (continuousCohomology 2
      (ofDiscreteModule ℤ (AbsoluteGaloisGroup F) (MuTwistPower F (ℓ ^ n) i))) :=
    finite_continuousCohomology_bocksteinTower (fun k ↦ MuTwistPower F (ℓ ^ k) i)
      (fun k _ ↦ (pow_one ℓ).symm ▸ muTwistPowerBocksteinShortExact F ℓ hℓ i k) 2 n
  exact Finite.of_equiv _ (explicitH2AddEquivContinuousCohomology _ _).symm.toEquiv
/-- **Soulé's Theorem 5 (Projective-Limit & $\mathbb{Z}_\ell$-Module Finiteness)** under `≤ B`. -/
theorem soule_higherTwist_tower_and_padic_finite {ℓ : ℕ} [Fact ℓ.Prime] {M : Type*}
    [AddCommGroup M] [Module ℤ_[ℓ] M] [Module.Finite ℤ_[ℓ] M] {A : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Finite (A n)] (π : ∀ n, A (n + 1) →+ A n)
    (ρ : ∀ n, M →+ A n) (hex : ∀ n, Function.Exact (nsmulAddMonoidHom (ℓ ^ n) : M →+ M) (ρ n))
    {B : ℕ} (hB : ∀ n, Nat.card (A n) ≤ B) :
    Finite (InverseLimitTower A π) ∧ Nat.card (InverseLimitTower A π) ≤ B ∧
      Finite M ∧ Nat.card M ≤ B :=
  ⟨finite_inverseLimitTower_of_natCard_le π hB, natCard_inverseLimitTower_le π hB,
    soule_finite_padicModule_of_bockstein_exact ρ hex hB,
    soule_natCard_padicModule_le_of_bockstein_exact ρ hex hB⟩

/-! #### Unconditional Higher-Twist Vanishing for All $i \ge 2$ at $F = \mathbb{Q}, \ell = 3$ -/

private lemma scs_zmod_three_unit_pow_odd (u : (ZMod 3)ˣ) (k : ℕ) :
    ((u : (ZMod 3)ˣ) : ZMod 3) ^ (2 * k + 1) = ((u : (ZMod 3)ˣ) : ZMod 3) := by
  have hsq : ((u : (ZMod 3)ˣ) : ZMod 3) ^ 2 = 1 := by
    revert u
    decide
  rw [pow_add, pow_mul, hsq, one_pow, one_mul, pow_one]
/-- **Direct rational odd-weight untwisting at `ℓ = 3`**: `χ_3 ^ (2k+1) = χ_3` on `G_ℚ`. -/
@[expose]
def h2MuTwistPowerRatThreeOddEquiv (k : ℕ) :
    H2 (AbsoluteGaloisGroup ℚ) (MuTwistPower ℚ 3 (2 * k + 1)) ≃+
      H2 (AbsoluteGaloisGroup ℚ) (KummerCoeff ℚ 3) :=
  let h3 : IsUnit ((3 : ℕ) : ℚ) := Ne.isUnit (by norm_num)
  have _ : NeZero 3 := ⟨by decide⟩
  let e : MuTwistPower ℚ 3 (2 * k + 1) ≃+ KummerCoeff ℚ 3 :=
    muTwistPowerRestrEquivKummer ℚ 3 h3 (2 * k + 1)
  explicitCoeff2Equiv (AbsoluteGaloisGroup ℚ) (MuTwistPower ℚ 3 (2 * k + 1)) e
    continuous_of_discreteTopology continuous_of_discreteTopology fun g z ↦ by
      rw [muTwistPower_smul_eq_cyclotomicCharMod_pow ℚ 3 h3 (2 * k + 1) g z,
        scs_zmod_three_unit_pow_odd (cyclotomicCharMod ℚ 3 h3 g) k]
      change e.toAddMonoidHom (((cyclotomicCharMod ℚ 3 h3 g : (ZMod 3)ˣ) : ZMod 3) • z) = g • e z
      rw [ZMod.map_smul e.toAddMonoidHom]
      exact (cyclotomicCharMod_smul_kummerCoeff ℚ 3 h3 g (e z)).symm
/-- Direct `{v_3}`-unramified odd-weight cohomology subgroup over `ℚ`. -/
@[expose]
def unramifiedRatThreeOddH2MuTwistPower (k : ℕ) :
    AddSubgroup (H2 (AbsoluteGaloisGroup ℚ) (MuTwistPower ℚ 3 (2 * k + 1))) :=
  (unramifiedOutsideH2Kummer ℚ {sBrauerRatPlaceThree} 3).comap
    (h2MuTwistPowerRatThreeOddEquiv k).toAddMonoidHom
/-- **Unconditional direct rational vanishing for all odd weights `i = 2k + 1` at `ℓ = 3`**. -/
theorem subsingleton_unramifiedRatThreeOddH2MuTwistPower (k : ℕ) :
    Subsingleton (unramifiedRatThreeOddH2MuTwistPower k) := by
  have hsub3 := subsingleton_unramifiedOutsideH2Kummer_rat_singleton_odd_prime_pow
    Nat.prime_three (by decide) 1
  rw [pow_one] at hsub3
  have _ : Subsingleton (unramifiedOutsideH2Kummer ℚ {sBrauerRatPlaceThree} 3) := hsub3
  let f : unramifiedRatThreeOddH2MuTwistPower k →
      unramifiedOutsideH2Kummer ℚ {sBrauerRatPlaceThree} 3 :=
    fun x ↦ ⟨h2MuTwistPowerRatThreeOddEquiv k x.1, x.2⟩
  have hinj : Function.Injective f := fun x y hxy ↦
    Subtype.ext ((h2MuTwistPowerRatThreeOddEquiv k).injective (congrArg Subtype.val hxy))
  exact hinj.subsingleton
/-- **100% Unconditional Higher-Twist Vanishing & Finiteness for EVERY Integer `i ≥ 2`** at
`F = ℚ, ℓ = 3, S = {v_3}` (both at finite level and in the inverse limit tower). -/
theorem subsingleton_higherTwistTower_rat_three {i : ℕ} (_hi : 2 ≤ i)
    (π : ∀ n : ℕ,
      ↥(unramifiedOutsideH2Kummer (CyclotomicField 3 ℚ)
          (cyclotomicSPrimeFinset 3 (CyclotomicField 3 ℚ)) (3 ^ (n + 1))) →+
        ↥(unramifiedOutsideH2Kummer (CyclotomicField 3 ℚ)
          (cyclotomicSPrimeFinset 3 (CyclotomicField 3 ℚ)) (3 ^ n))) :
    (∀ k : ℕ, Subsingleton (unramifiedRatThreeOddH2MuTwistPower k)) ∧
      Subsingleton (unramifiedCyclotomicH2MuTwistPower ℚ (CyclotomicField 3 ℚ)
        (cyclotomicFieldRatEmbedding 3) (cyclotomicSPrimeFinset 3 (CyclotomicField 3 ℚ)) 3 i) ∧
      Finite (unramifiedCyclotomicH2MuTwistPower ℚ (CyclotomicField 3 ℚ)
        (cyclotomicFieldRatEmbedding 3) (cyclotomicSPrimeFinset 3 (CyclotomicField 3 ℚ)) 3 i) ∧
      Subsingleton (InverseLimitTower
        (fun n ↦ ↥(unramifiedOutsideH2Kummer (CyclotomicField 3 ℚ)
          (cyclotomicSPrimeFinset 3 (CyclotomicField 3 ℚ)) (3 ^ n))) π) ∧
      Finite (InverseLimitTower
        (fun n ↦ ↥(unramifiedOutsideH2Kummer (CyclotomicField 3 ℚ)
          (cyclotomicSPrimeFinset 3 (CyclotomicField 3 ℚ)) (3 ^ n))) π) := by
  have hsub_i : Subsingleton (unramifiedCyclotomicH2MuTwistPower ℚ (CyclotomicField 3 ℚ)
      (cyclotomicFieldRatEmbedding 3) (cyclotomicSPrimeFinset 3 (CyclotomicField 3 ℚ)) 3 i) := by
    rcases Nat.even_or_odd' i with ⟨k, rfl | rfl⟩
    · exact subsingleton_unramifiedCyclotomicH2MuTwistPower_of_card_le_one ℚ
        (CyclotomicField 3 ℚ) (cyclotomicFieldRatEmbedding 3)
        (by rw [card_cyclotomicSPrimeFinset]) 3 (by decide) (2 * k)
    · exact subsingleton_unramifiedCyclotomicH2MuTwistPower_of_card_le_one ℚ
        (CyclotomicField 3 ℚ) (cyclotomicFieldRatEmbedding 3)
        (by rw [card_cyclotomicSPrimeFinset]) 3 (by decide) (2 * k + 1)
  have _ : ∀ n, Subsingleton ↥(unramifiedOutsideH2Kummer (CyclotomicField 3 ℚ)
      (cyclotomicSPrimeFinset 3 (CyclotomicField 3 ℚ)) (3 ^ n)) := fun n ↦
    subsingleton_unramifiedOutsideH2Kummer_of_card_le_one_of_odd (CyclotomicField 3 ℚ)
      (by rw [card_cyclotomicSPrimeFinset]) (Odd.pow ⟨1, rfl⟩)
  have _ := subsingleton_inverseLimitTower_of_forall_subsingleton
    (A := fun n ↦ ↥(unramifiedOutsideH2Kummer (CyclotomicField 3 ℚ)
      (cyclotomicSPrimeFinset 3 (CyclotomicField 3 ℚ)) (3 ^ n))) π
  exact ⟨subsingleton_unramifiedRatThreeOddH2MuTwistPower, hsub_i, Finite.of_subsingleton,
    inferInstance, Finite.of_subsingleton⟩

/-! #### Sharpness Counterexample 1: Failure at $\ell = 2$ -/

/-- **Sharpness at `ℓ = 2` on the Tame Kernel**: `milnorTameKernel ℤ ℚ ⊗ ℤ_[2] ≃+ ZMod 2`. -/
@[expose]
def milnorTameKernelIntTensorPadicTwoEquivZModTwo :
    TensorProduct ℤ (milnorTameKernel ℤ ℚ) ℤ_[2] ≃+ ZMod 2 := by
  let bil : milnorTameKernel ℤ ℚ →ₗ[ℤ] ℤ_[2] →ₗ[ℤ] ZMod 2 :=
    LinearMap.mk₂ ℤ (fun x c ↦ milnorTameKernelIntEquivZModTwo x * PadicInt.toZMod c)
      (fun x₁ x₂ c ↦ by rw [map_add, add_mul])
      (fun k x c ↦ by
        rw [map_zsmul milnorTameKernelIntEquivZModTwo k x, zsmul_eq_mul, zsmul_eq_mul, mul_assoc])
      (fun x c₁ c₂ ↦ by rw [map_add, mul_add])
      (fun k x c ↦ by
        change milnorTameKernelIntEquivZModTwo x * PadicInt.toZMod (k • c) = _
        rw [zsmul_eq_mul, map_mul, map_intCast, mul_left_comm, ← zsmul_eq_mul])
  let fwd : TensorProduct ℤ (milnorTameKernel ℤ ℚ) ℤ_[2] →+ ZMod 2 :=
    (TensorProduct.lift bil).toAddMonoidHom
  let bwd : ZMod 2 →+ TensorProduct ℤ (milnorTameKernel ℤ ℚ) ℤ_[2] :=
    { toFun := fun z ↦ (milnorTameKernelIntEquivZModTwo.symm z) ⊗ₜ[ℤ] (1 : ℤ_[2])
      map_zero' := by rw [map_zero, TensorProduct.zero_tmul]
      map_add' := fun z₁ z₂ ↦ by rw [map_add, TensorProduct.add_tmul] }
  exact
    { toFun := fwd, invFun := bwd
      left_inv := fun t ↦ by
        refine TensorProduct.inductionOn t (fun x c ↦ ?_) fun _ _ h₁ h₂ ↦ by
          rw [map_add, map_add, h₁, h₂]
        have hker : c - ((PadicInt.toZMod c).val : ℤ_[2]) ∈
            RingHom.ker (PadicInt.toZMod (p := 2)) := by
          rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
        rw [PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
          Ideal.mem_span_singleton] at hker
        obtain ⟨d, hd⟩ := hker
        have hc : c = (((PadicInt.toZMod c).val : ℤ) • (1 : ℤ_[2])) + (2 : ℤ) • d := by
          simpa [two_mul] using (eq_add_of_sub_eq' hd :
            c = ((PadicInt.toZMod c).val : ℤ_[2]) + (2 : ℕ) * d)
        have hx2 : (2 : ℤ) • x = 0 := by
          rw [two_zsmul, ← two_nsmul]
          exact two_nsmul_milnorTameKernel_int_rat x
        change (milnorTameKernelIntEquivZModTwo.symm
          (milnorTameKernelIntEquivZModTwo x * PadicInt.toZMod c)) ⊗ₜ[ℤ] (1 : ℤ_[2]) = x ⊗ₜ[ℤ] c
        conv_rhs => rw [hc]
        rw [TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, hx2,
          TensorProduct.zero_tmul, add_zero]
        have hz_eq : milnorTameKernelIntEquivZModTwo.symm
            (milnorTameKernelIntEquivZModTwo x * PadicInt.toZMod c) =
            ((PadicInt.toZMod c).val : ℤ) • x := by
          apply milnorTameKernelIntEquivZModTwo.injective
          rw [AddEquiv.apply_symm_apply, map_zsmul, zsmul_eq_mul, Int.cast_natCast,
            ZMod.natCast_zmod_val, mul_comm]
        rw [hz_eq]
      right_inv := fun z ↦ by
        change milnorTameKernelIntEquivZModTwo (milnorTameKernelIntEquivZModTwo.symm z) *
          PadicInt.toZMod (1 : ℤ_[2]) = z
        rw [AddEquiv.apply_symm_apply, map_one, mul_one]
      map_add' := map_add fwd }
/-- **Combined `ℓ = 2` Sharpness Theorem**: non-vanishing at `ℓ = 2` and restriction failure. -/
theorem sharpness_prime_two_failure :
    Nat.card (TensorProduct ℤ (milnorTameKernel ℤ ℚ) ℤ_[2]) = 2 ∧
      Nat.card (sBrauerTorsion ℚ {sBrauerRatPlaceTwo} 2) = 2 ∧
      Nat.card (unramifiedOutsideH2Kummer ℚ {sBrauerRatPlaceTwo} 2) = 2 ∧
      sBrauerRatHamiltonClass ≠ 0 ∧
      ¬ Function.Injective
        (explicitRes2 (AbsoluteGaloisGroup ℝ) (KummerCoeff ℝ 2)
          (⊥ : Subgroup (AbsoluteGaloisGroup ℝ))) :=
  ⟨(Nat.card_congr milnorTameKernelIntTensorPadicTwoEquivZModTwo.toEquiv).trans (Nat.card_zmod 2),
    natCard_sBrauerTorsion_rat_two,
    (Nat.card_congr (unramifiedOutsideH2KummerEquiv ℚ {sBrauerRatPlaceTwo} 2
      (by decide)).toEquiv).trans natCard_sBrauerTorsion_rat_two,
    sBrauerRatHamiltonClass_ne_zero, not_injective_explicitRes2_real_kummerCoeff_two⟩

/-! #### Sharpness Counterexample 2: Weight $i = 1$ Infinite Rank at $S = \{v_3, v_5\}, \ell = 3$ -/

/-- At weight `i = 1`, `S = {v_3, v_5}`, `ℓ = 3`, level `3 ^ n` has exact order `3 ^ n`. -/
theorem natCard_unramifiedOutsideH2Kummer_rat_three_five_pow (n : ℕ) :
    Nat.card (sBrauerTorsion ℚ sBrauerRatThreeFiveFinset (3 ^ n)) = 3 ^ n ∧
      Nat.card (unramifiedOutsideH2Kummer ℚ sBrauerRatThreeFiveFinset (3 ^ n)) = 3 ^ n := by
  have hne : sBrauerRatThreeFiveFinset.Nonempty := ⟨sBrauerRatPlaceThree, by simp⟩
  have hodd : Odd (3 ^ n) := Odd.pow ⟨1, rfl⟩
  refine ⟨?_, ?_⟩
  · rw [natCard_sBrauerTorsion_of_nonempty_of_odd ℚ hne hodd, card_sBrauerRatThreeFiveFinset]
    exact pow_one (3 ^ n)
  · rw [natCard_unramifiedOutsideH2Kummer_of_nonempty_of_odd ℚ hne hodd,
      card_sBrauerRatThreeFiveFinset]
    exact pow_one (3 ^ n)
/-- Transition step on the weight-`1` `{v_3, v_5}`-unramified `3 ^ n`-Kummer tower. -/
@[expose]
def ratThreeFiveUnramifiedKummerStep (n : ℕ) :
    ↥(unramifiedOutsideH2Kummer ℚ sBrauerRatThreeFiveFinset (3 ^ (n + 1))) →+
      ↥(unramifiedOutsideH2Kummer ℚ sBrauerRatThreeFiveFinset (3 ^ n)) :=
  unramifiedOutsideH2KummerTransition ℚ sBrauerRatThreeFiveFinset
    (pow_ne_zero (n + 1) (by decide)) (pow_dvd_pow 3 n.le_succ)
private lemma scs_evalHom_surjective_of_step_surjective :
    ∀ (N : ℕ) {A : ℕ → Type*} [∀ n, AddCommGroup (A n)] {π : ∀ n, A (n + 1) →+ A n},
      (∀ n, Function.Surjective (π n)) →
        Function.Surjective (InverseLimitTower.evalHom (π := π) N)
  | 0, A, _, π, hsurj, a₀ =>
    let seq : ∀ n, A n := Nat.rec a₀ fun n cur ↦ Classical.choose (hsurj n cur)
    ⟨⟨seq, fun n ↦ Classical.choose_spec (hsurj n (seq n))⟩, rfl⟩
  | N + 1, A, _, π, hsurj, a => by
    obtain ⟨s', hs'⟩ := scs_evalHom_surjective_of_step_surjective N (A := fun n ↦ A (n + 1))
      (π := fun n ↦ π (n + 1)) (fun n ↦ hsurj (n + 1)) a
    refine ⟨⟨fun n ↦ Nat.casesOn n (π 0 (s'.1 0)) (fun k ↦ s'.1 k), fun n ↦ ?_⟩, ?_⟩
    · cases n with
      | zero => rfl
      | succ k => exact s'.2 k
    · exact hs'
/-- **Weight `i = 1` Sharpness Theorem**: at `S = {v_3, v_5}` (`|S| = 2`), `ℓ = 3`, level `n` has
cardinality `3 ^ n` and both inverse limit towers are **infinite** (`¬ Finite`). -/
theorem sharpness_weight_one_infinite_tower :
    (∀ n : ℕ, Nat.card (sBrauerTorsion ℚ sBrauerRatThreeFiveFinset (3 ^ n)) = 3 ^ n) ∧
      (∀ n : ℕ,
        Nat.card (unramifiedOutsideH2Kummer ℚ sBrauerRatThreeFiveFinset (3 ^ n)) = 3 ^ n) ∧
      sBrauerRatCubicWitness ≠ 0 ∧
      ¬ Finite (InverseLimitTower
        (fun n ↦ ↥(unramifiedOutsideH2Kummer ℚ sBrauerRatThreeFiveFinset (3 ^ n)))
        ratThreeFiveUnramifiedKummerStep) ∧
      ¬ Finite (InverseLimitTower (fun n ↦ Fin 1 → ZMod (3 ^ n))
        (brauerInvariantTransition 3 1)) := by
  refine ⟨fun n ↦ (natCard_unramifiedOutsideH2Kummer_rat_three_five_pow n).1,
    fun n ↦ (natCard_unramifiedOutsideH2Kummer_rat_three_five_pow n).2,
    sBrauerRatCubicWitness_ne_zero, fun hFin ↦ ?_, not_finite_brauerInvariantTower_three_one⟩
  let B := Nat.card (InverseLimitTower
    (fun n ↦ ↥(unramifiedOutsideH2Kummer ℚ sBrauerRatThreeFiveFinset (3 ^ n)))
    ratThreeFiveUnramifiedKummerStep)
  have hsurj : ∀ n, Function.Surjective (ratThreeFiveUnramifiedKummerStep n) := fun n ↦
    unramifiedOutsideH2KummerTransition_surjective_of_odd ℚ sBrauerRatThreeFiveFinset
      (Odd.pow ⟨1, rfl⟩) (pow_dvd_pow 3 n.le_succ)
  have hle : Nat.card (unramifiedOutsideH2Kummer ℚ sBrauerRatThreeFiveFinset (3 ^ B)) ≤ B :=
    Nat.card_le_card_of_surjective _ (scs_evalHom_surjective_of_step_surjective B hsurj)
  rw [(natCard_unramifiedOutsideH2Kummer_rat_three_five_pow B).2] at hle
  exact not_lt_of_ge hle
    (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by decide : 2 ≤ 3) B))

end SouleHigherTwistsAndSharpness

end PaperLib.NumberTheory.Iwasawa.SouleChernSurjectivity

end
