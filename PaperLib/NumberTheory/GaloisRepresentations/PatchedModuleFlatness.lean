module
public import
  PaperLib.NumberTheory.GaloisRepresentations.AuxiliaryPrimeSystem
public import
  PaperLib.NumberTheory.GaloisRepresentations.AuxiliaryPrimeSystem.ChebotarevPrimeSieving
public import
  PaperLib.NumberTheory.GaloisRepresentations.AuxiliaryPrimeSystem.GreenbergWilesDuality
public import
  PaperLib.NumberTheory.GaloisRepresentations.PatchedModuleFlatness.AuslanderBuchsbaumFree
public import
  PaperLib.NumberTheory.GaloisRepresentations.PatchedModuleFlatness.DeformationHeckeIso
public import
  PaperLib.NumberTheory.GaloisRepresentations.PatchedModuleFlatness.PowerSeriesAugmentation
public import
  PaperLib.NumberTheory.GaloisRepresentations.PatchedModuleFlatness.UltrafilterLimitRing
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
/-!
# Ultrafilter Patching, Patched Flatness, and $R_{\mathcal{S}} \simeq T_{\mathcal{S}}$

End-to-end synthesis of **Diamond–Fujiwara–Kisin Ultrafilter Limit Patching** over
$S_\infty = \mathcal{O}[\![y_1, \dots, y_r]\!]$, **Auslander–Buchsbaum Maximal-Depth Freeness**,
and **$R_\infty \simeq T_\infty$ / $R_{\mathcal{S}} \simeq T_{\mathcal{S}}$ Modularity Lifting**
(`PatchedModuleFlatness.tex`, `\label{sec:pmf-overview}`):
1. **Patching Towers**: adic uniqueness, inertia transitions, and `InertiaPatchingTower`.
2. **Auslander–Buchsbaum Freeness**: `ringKrullDim S_∞ = r + 1` and coinvariant rank conservation.
3. **Modularity Lifting**: balanced $g = r$ matching, $R_\infty \simeq T_\infty$, $R_S \simeq T_S$.
4. **Witnesses and Sharpness**: `r = 1, 2` DVR witnesses and four-pillar sharpness counterexamples.

## References
* F. Diamond (1997), *The Taylor-Wiles method for modules*, Invent. Math. **128**, 379–391 (§2,
  Proposition 2.1 and Theorem 2.4).
* R. Taylor and A. Wiles (1995), *Ring-theoretic properties of certain Hecke algebras*, Ann. of
  Math. **141**, 553–572 (§3, Theorem 1).
* M. Kisin (2009), *Moduli of finite flat group schemes, and modularity*, Ann. of Math. **170**,
  1085–1180 (§3, Ultrafilter Patching).
* H. Matsumura (1986), *Commutative Ring Theory*, Cambridge Univ. Press (§16 and §19).
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.PatchedModuleFlatness
open scoped NumberTheory.GaloisRepresentations.PatchedModuleFlatness.UltrafilterLimitRing
open scoped NumberTheory.GaloisRepresentations.PatchedModuleFlatness.PowerSeriesAugmentation
open scoped NumberTheory.GaloisRepresentations.PatchedModuleFlatness.AuslanderBuchsbaumFree
open scoped NumberTheory.GaloisRepresentations.PatchedModuleFlatness.DeformationHeckeIso
open scoped NumberTheory.GaloisRepresentations.AuxiliaryPrimeSystem.GreenbergWilesDuality
open scoped NumberTheory.GaloisRepresentations.AuxiliaryPrimeSystem.ChebotarevPrimeSieving
open scoped Pointwise TensorProduct
open NumberTheory.GaloisRepresentations.AuxiliaryPrimeSystem
open UltrafilterLimitRing.PatchedInverseLimit
universe u v

/-! ### 1. Ultrafilter Patching Towers over $S_\infty = \mathcal{O}[\![y_1, \dots, y_r]\!]$ -/
local instance instFiniteAddMonoidAlgebra {R M : Type*} [Semiring R] [Finite R] [Finite M] :
    Finite (AddMonoidAlgebra R M) :=
  Finite.of_injective (fun x : AddMonoidAlgebra R M ↦ (x.coeff : M → R))
    fun _ _ h ↦ AddMonoidAlgebra.ext (DFunLike.coe_injective h)
local instance instFiniteZModPrimePow (p : ℕ) [NeZero p] (k : ℕ) : Finite (ZMod (p ^ k)) :=
  have hp : NeZero (p ^ k) := ⟨pow_ne_zero k (NeZero.ne p)⟩
  @Fintype.finite _ (@ZMod.fintype (p ^ k) hp)
local instance instFiniteEndOfFinite {M : Type*} [AddCommMonoid M] [Finite M] :
    Finite (AddMonoid.End M) := UltrafilterLimitRing.finite_addMonoidEnd
local instance instNontrivialMvPowerSeries {σ O : Type*} [CommRing O] [Nontrivial O] :
    Nontrivial (MvPowerSeries σ O) :=
  ⟨⟨1, 0, fun h ↦ one_ne_zero (by
    have hc := congrArg (MvPowerSeries.constantCoeff : MvPowerSeries σ O →+* O) h
    rwa [map_one, map_zero] at hc)⟩⟩
local instance instIsDomainMvPowerSeries {σ O : Type*} [CommRing O] [IsDomain O] :
    IsDomain (MvPowerSeries σ O) := NoZeroDivisors.to_isDomain (MvPowerSeries σ O)
local instance instFaithfulSMulPi {R : Type*} [Semiring R] (d : ℕ) [NeZero d] :
    FaithfulSMul R (Fin d → R) :=
  ⟨fun {c₁ c₂} hc ↦ by simpa using congrFun (hc (fun _ ↦ 1)) ⟨0, NeZero.pos d⟩⟩
section NilpotentPowerSeriesUniqueness
private lemma sup_span_singleton_pow_eq_bot {A : Type*} [CommRing A] {a : A} {m : ℕ}
    (ha : a ^ m = 0) {J : Ideal A} {n : ℕ} (hJ : J ^ n = ⊥) :
    (Ideal.span {a} ⊔ J) ^ (m * n) = ⊥ := by
  let qmk : A →+* A ⧸ J := Ideal.Quotient.mk J
  have hmap : Ideal.map qmk ((Ideal.span {a} ⊔ J) ^ m) = ⊥ := by
    rw [Ideal.map_pow, Ideal.map_sup, Ideal.map_span, Set.image_singleton, Ideal.map_quotient_self,
      sup_bot_eq, Ideal.span_singleton_pow, ← map_pow, ha, map_zero, Ideal.span_singleton_eq_bot]
  have hle : (Ideal.span {a} ⊔ J) ^ m ≤ J := fun x hx ↦ by
    have hm := Ideal.mem_map_of_mem qmk hx
    rw [hmap, Ideal.mem_bot] at hm
    exact Ideal.Quotient.eq_zero_iff_mem.mp hm
  rw [← le_bot_iff, pow_mul]
  exact le_trans (Ideal.pow_right_mono hle n) (le_of_eq hJ)
private lemma exists_pow_span_finset_eq_bot {A : Type*} [CommRing A] (s : Finset A) :
    (∀ x ∈ s, IsNilpotent x) → ∃ K : ℕ, Ideal.span (s : Set A) ^ K = ⊥ := by
  classical
  refine Finset.induction_on s (fun _ ↦ ⟨1, by rw [Finset.coe_empty, Ideal.span_empty, pow_one]⟩)
    fun a t _ ih hnil ↦ ?_
  obtain ⟨m, hm⟩ := hnil a (Finset.mem_insert_self a t)
  obtain ⟨n, hn⟩ := ih fun x hx ↦ hnil x (Finset.mem_insert_of_mem hx)
  refine ⟨m * n, ?_⟩
  rw [Finset.coe_insert, ← Set.singleton_union, Ideal.span_union]
  exact sup_span_singleton_pow_eq_bot hm hn
private lemma map_eq_zero_on_pow_augIdeal_of_nilpotent {O A : Type*} [CommRing O] [CommRing A]
    {r : ℕ} (φ : MvPowerSeries (Fin r) O →+* A)
    (hnil : ∀ i : Fin r, IsNilpotent (φ (MvPowerSeries.X i))) :
    ∃ K : ℕ, ∀ g ∈ PowerSeriesAugmentation.augIdeal O r ^ K, φ g = 0 := by
  classical
  let s : Finset A := Finset.univ.image (fun i : Fin r ↦ φ (MvPowerSeries.X i))
  obtain ⟨K, hK⟩ := exists_pow_span_finset_eq_bot s fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
    exact hnil i
  refine ⟨K, fun g hg ↦ ?_⟩
  have hcoe : (s : Set A) = φ '' Set.range (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    ext x
    simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
  have hmap : Ideal.map φ (PowerSeriesAugmentation.augIdeal O r ^ K) = ⊥ := by
    rw [PowerSeriesAugmentation.augIdeal_eq_span_X, Ideal.map_pow, Ideal.map_span, ← hcoe]
    exact hK
  have hmem := Ideal.mem_map_of_mem φ hg
  rwa [hmap, Ideal.mem_bot] at hmem
/-- Adic uniqueness of ring homomorphisms out of `MvPowerSeries (Fin r) O` sending every `X i` to a
nilpotent element (`\label{lem:pmf-nilpotent-ideal-uniqueness}`). -/
theorem mvPowerSeries_ringHom_ext_of_map_X_nilpotent {O A : Type*} [CommRing O] [CommRing A]
    {r : ℕ} {φ₁ φ₂ : MvPowerSeries (Fin r) O →+* A}
    (hC : ∀ c : O, φ₁ (MvPowerSeries.C c) = φ₂ (MvPowerSeries.C c))
    (hX : ∀ i : Fin r, φ₁ (MvPowerSeries.X i) = φ₂ (MvPowerSeries.X i))
    (hnil : ∀ i : Fin r, IsNilpotent (φ₁ (MvPowerSeries.X i))) : φ₁ = φ₂ := by
  obtain ⟨K₁, hK₁⟩ := map_eq_zero_on_pow_augIdeal_of_nilpotent φ₁ hnil
  obtain ⟨K₂, hK₂⟩ := map_eq_zero_on_pow_augIdeal_of_nilpotent φ₂ (fun i ↦ hX i ▸ hnil i)
  let K : ℕ := max K₁ K₂
  have hpoly : φ₁.comp (MvPolynomial.coeToMvPowerSeries.ringHom (R := O) (σ := Fin r)) =
      φ₂.comp (MvPolynomial.coeToMvPowerSeries.ringHom (R := O) (σ := Fin r)) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simpa [MvPolynomial.coe_C] using hC c
    · intro i
      simpa [MvPolynomial.coe_X] using hX i
  ext f
  have hrem : f - ↑(MvPowerSeries.truncTotal K f) ∈ PowerSeriesAugmentation.augIdeal O r ^ K :=
    PowerSeriesAugmentation.mem_pow_augIdeal_iff.mpr fun m hm ↦ by
      rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_truncTotal _ hm, sub_self]
  have heq₁ : φ₁ f = φ₁ ↑(MvPowerSeries.truncTotal K f) := sub_eq_zero.mp (by
    rw [← map_sub]
    exact hK₁ _ (Ideal.pow_le_pow_right (le_max_left K₁ K₂) hrem))
  have heq₂ : φ₂ f = φ₂ ↑(MvPowerSeries.truncTotal K f) := sub_eq_zero.mp (by
    rw [← map_sub]
    exact hK₂ _ (Ideal.pow_le_pow_right (le_max_right K₁ K₂) hrem))
  rw [heq₁, heq₂]
  exact DFunLike.congr_fun hpoly (MvPowerSeries.truncTotal K f)
end NilpotentPowerSeriesUniqueness
section InertiaTowerTransitions
/-- Coordinatewise reduction `(Fin r → ZMod (p ^ b)) →+ (Fin r → ZMod (p ^ a))` for `a ≤ b`
(`\label{def:pmf-inertia-group-transitions}`). -/
def inertiaGroupProj (r p : ℕ) {a b : ℕ} (hab : a ≤ b) :
    PowerSeriesAugmentation.InertiaGroup r p b →+ PowerSeriesAugmentation.InertiaGroup r p a where
  toFun g i := ZMod.castHom (Nat.pow_dvd_pow p hab) (ZMod (p ^ a)) (g i)
  map_zero' := funext fun _ ↦ map_zero _
  map_add' g₁ g₂ := funext fun i ↦ map_add _ (g₁ i) (g₂ i)
/-- Coordinate evaluation of `inertiaGroupProj` (`\label{def:pmf-inertia-group-transitions}`). -/
@[scoped simp] theorem inertiaGroupProj_apply (r p : ℕ) {a b : ℕ} (hab : a ≤ b)
    (g : PowerSeriesAugmentation.InertiaGroup r p b) (i : Fin r) :
    inertiaGroupProj r p hab g i = ZMod.castHom (Nat.pow_dvd_pow p hab) (ZMod (p ^ a)) (g i) := rfl
private lemma inertiaGroupProj_surjective (r p : ℕ) {a b : ℕ} (hab : a ≤ b) :
    Function.Surjective (inertiaGroupProj r p hab) := fun g ↦ by
  have hsurj : Function.Surjective (ZMod.castHom (Nat.pow_dvd_pow p hab) (ZMod (p ^ a))) :=
    ZMod.castHom_surjective (Nat.pow_dvd_pow p hab)
  exact ⟨fun i ↦ Classical.choose (hsurj (g i)),
    funext fun i ↦ Classical.choose_spec (hsurj (g i))⟩
section GroupAlgebraTrans
variable {O₁ O₂ : Type*} [CommRing O₁] [CommRing O₂]
/-- Ring transition `InertiaGroupAlgebra O₁ r p b →+* InertiaGroupAlgebra O₂ r p a` along `φ` and
`hab : a ≤ b` (`\label{def:pmf-inertia-group-transitions}`). -/
noncomputable def inertiaGroupAlgebraTrans (φ : O₁ →+* O₂) (r p : ℕ) {a b : ℕ} (hab : a ≤ b) :
    PowerSeriesAugmentation.InertiaGroupAlgebra O₁ r p b →+*
      PowerSeriesAugmentation.InertiaGroupAlgebra O₂ r p a :=
  (AddMonoidAlgebra.mapRingHom (PowerSeriesAugmentation.InertiaGroup r p a) φ).comp
    (AddMonoidAlgebra.mapDomainRingHom O₁ (inertiaGroupProj r p hab))
/-- Action of `inertiaGroupAlgebraTrans` on `AddMonoidAlgebra.single g c`
(`\label{def:pmf-inertia-group-transitions}`). -/
@[scoped simp]
theorem inertiaGroupAlgebraTrans_single (φ : O₁ →+* O₂) (r p : ℕ) {a b : ℕ} (hab : a ≤ b)
    (g : PowerSeriesAugmentation.InertiaGroup r p b) (c : O₁) :
    inertiaGroupAlgebraTrans φ r p hab (AddMonoidAlgebra.single g c) =
      AddMonoidAlgebra.single (inertiaGroupProj r p hab g) (φ c) := by
  simp [inertiaGroupAlgebraTrans]
private lemma inertiaGroupAlgebraTrans_inertiaGroupGen (φ : O₁ →+* O₂) (r p : ℕ) {a b : ℕ}
    (hab : a ≤ b) (i : Fin r) :
    inertiaGroupAlgebraTrans φ r p hab (PowerSeriesAugmentation.inertiaGroupGen O₁ p b i) =
      PowerSeriesAugmentation.inertiaGroupGen O₂ p a i := by
  have h1 : 1 + PowerSeriesAugmentation.inertiaGroupGen O₁ p b i =
      AddMonoidAlgebra.single (Pi.single i (1 : ZMod (p ^ b))) (1 : O₁) := by
    have hsub : AddMonoidAlgebra.single (Pi.single i (1 : ZMod (p ^ b))) (1 : O₁) - 1 =
        PowerSeriesAugmentation.inertiaGroupGen O₁ p b i := rfl
    rw [← hsub, add_sub_cancel]
  have h2 : 1 + PowerSeriesAugmentation.inertiaGroupGen O₂ p a i =
      AddMonoidAlgebra.single (Pi.single i (1 : ZMod (p ^ a))) (1 : O₂) := by
    have hsub : AddMonoidAlgebra.single (Pi.single i (1 : ZMod (p ^ a))) (1 : O₂) - 1 =
        PowerSeriesAugmentation.inertiaGroupGen O₂ p a i := rfl
    rw [← hsub, add_sub_cancel]
  have hsgl : inertiaGroupProj r p hab (Pi.single i (1 : ZMod (p ^ b))) =
      Pi.single i (1 : ZMod (p ^ a)) := by
    ext j
    rw [inertiaGroupProj_apply]
    by_cases hji : j = i
    · subst hji
      rw [Pi.single_eq_same, Pi.single_eq_same, map_one]
    · rw [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hji, map_zero]
  have himg := congrArg (inertiaGroupAlgebraTrans φ r p hab) h1
  rw [map_add, map_one, inertiaGroupAlgebraTrans_single, hsgl, map_one, ← h2] at himg
  exact add_left_cancel himg
/-- Surjectivity of `inertiaGroupAlgebraTrans` when `φ` is surjective
(`\label{def:pmf-inertia-group-transitions}`). -/
theorem inertiaGroupAlgebraTrans_surjective {φ : O₁ →+* O₂} (hφ : Function.Surjective φ)
    (r p : ℕ) {a b : ℕ} (hab : a ≤ b) :
    Function.Surjective (inertiaGroupAlgebraTrans φ r p hab) := by
  refine (AddMonoidAlgebra.map_surjective (f := φ.toAddMonoidHom) hφ).comp fun y ↦ ?_
  obtain ⟨x, hx⟩ := Finsupp.mapDomain_surjective (M := O₁) (inertiaGroupProj_surjective r p hab)
    y.coeff
  exact ⟨AddMonoidAlgebra.ofCoeff x, AddMonoidAlgebra.ext hx⟩
end GroupAlgebraTrans
section DepthCone
variable {O O_k : Type*} [CommRing O] [CommRing O_k]
/-- Depth-`k` specialization of `MvPowerSeries (Fin r) O` into `InertiaGroupAlgebra O_k r p k`
(`\label{thm:pmf-diamond-cone-into-inverse-limit}`). -/
noncomputable def diamondToInertiaAtDepth (projO : O →+* O_k) (r p k : ℕ) (hp : p.Prime)
    (hnil : IsNilpotent (p : O_k)) :
    MvPowerSeries (Fin r) O →+* PowerSeriesAugmentation.InertiaGroupAlgebra O_k r p k :=
  (PowerSeriesAugmentation.inertiaPowerSeriesEval O_k r p k hp hnil).toRingHom.comp
    (MvPowerSeries.map projO)
/-- `diamondToInertiaAtDepth` on constants `C c`
(`\label{thm:pmf-diamond-cone-into-inverse-limit}`). -/
@[scoped simp] theorem diamondToInertiaAtDepth_C (projO : O →+* O_k) (r p k : ℕ) (hp : p.Prime)
    (hnil : IsNilpotent (p : O_k)) (c : O) :
    diamondToInertiaAtDepth projO r p k hp hnil (MvPowerSeries.C c) =
      algebraMap O_k (PowerSeriesAugmentation.InertiaGroupAlgebra O_k r p k) (projO c) := by
  simp [diamondToInertiaAtDepth]
/-- `diamondToInertiaAtDepth` on variables `X i`
(`\label{thm:pmf-diamond-cone-into-inverse-limit}`). -/
@[scoped simp] theorem diamondToInertiaAtDepth_X (projO : O →+* O_k) (r p k : ℕ) (hp : p.Prime)
    (hnil : IsNilpotent (p : O_k)) (i : Fin r) :
    diamondToInertiaAtDepth projO r p k hp hnil (MvPowerSeries.X i) =
      PowerSeriesAugmentation.inertiaGroupGen O_k p k i := by
  simp [diamondToInertiaAtDepth]
/-- Every level-`N` (`k ≤ N`) inertia ideal vanishes under `diamondToInertiaAtDepth` at depth `k`
(`\label{thm:pmf-diamond-cone-into-inverse-limit}`). -/
theorem inertiaLevelIdeal_le_ker_diamondToInertiaAtDepth (projO : O →+* O_k) (r p : ℕ) {k N : ℕ}
    (hkN : k ≤ N) (hp : p.Prime) (hnil : IsNilpotent (p : O_k)) :
    PowerSeriesAugmentation.inertiaLevelIdeal O r p N ≤
      RingHom.ker (diamondToInertiaAtDepth projO r p k hp hnil) := by
  refine le_trans (PowerSeriesAugmentation.inertiaLevelIdeal_le_of_le O r p hkN) fun f hf ↦ ?_
  have hmem : MvPowerSeries.map projO f ∈ PowerSeriesAugmentation.inertiaLevelIdeal O_k r p k := by
    refine Submodule.span_induction ?_
      (by
        rw [map_zero]
        exact Ideal.zero_mem _)
      (fun _ _ _ _ hx hy ↦ by
        rw [map_add]
        exact Ideal.add_mem _ hx hy)
      (fun a _ _ hx ↦ by
        rw [smul_eq_mul, map_mul]
        exact Ideal.mul_mem_left _ _ hx) hf
    rintro _ ⟨i, rfl⟩
    have h1 : PowerSeriesAugmentation.inertiaRelator O p k i =
        (1 + MvPowerSeries.X i) ^ (p ^ k) - 1 := rfl
    have h2 : PowerSeriesAugmentation.inertiaRelator O_k p k i =
        (1 + MvPowerSeries.X i) ^ (p ^ k) - 1 := rfl
    rw [h1, map_sub, map_pow, map_add, map_one, MvPowerSeries.map_X, ← h2]
    exact PowerSeriesAugmentation.inertiaRelator_mem_inertiaLevelIdeal O_k p k i
  exact PowerSeriesAugmentation.inertiaLevelIdeal_le_ker_inertiaPowerSeriesEval O_k r p k hp hnil
    hmem
end DepthCone
/-- Tower compatibility of `diamondToInertiaAtDepth` across depth transitions `b → a`
(`\label{thm:pmf-diamond-cone-into-inverse-limit}`). -/
theorem inertiaGroupAlgebraTrans_diamondToInertiaAtDepth {O O₁ O₂ : Type*}
    [CommRing O] [CommRing O₁] [CommRing O₂]
    (proj₁ : O →+* O₁) (proj₂ : O →+* O₂) (φ : O₁ →+* O₂)
    (hcomp : φ.comp proj₁ = proj₂) (r p : ℕ) {a b : ℕ} (hab : a ≤ b)
    (hp : p.Prime) (hnil₁ : IsNilpotent (p : O₁)) (hnil₂ : IsNilpotent (p : O₂))
    (f : MvPowerSeries (Fin r) O) :
    inertiaGroupAlgebraTrans φ r p hab (diamondToInertiaAtDepth proj₁ r p b hp hnil₁ f) =
      diamondToInertiaAtDepth proj₂ r p a hp hnil₂ f := by
  have heq : (inertiaGroupAlgebraTrans φ r p hab).comp
      (diamondToInertiaAtDepth proj₁ r p b hp hnil₁) =
      diamondToInertiaAtDepth proj₂ r p a hp hnil₂ := by
    apply mvPowerSeries_ringHom_ext_of_map_X_nilpotent
    · intro c
      have hc : φ (proj₁ c) = proj₂ c := DFunLike.congr_fun hcomp c
      rw [RingHom.comp_apply, diamondToInertiaAtDepth_C, diamondToInertiaAtDepth_C]
      change inertiaGroupAlgebraTrans φ r p hab (AddMonoidAlgebra.single 0 (proj₁ c)) =
        AddMonoidAlgebra.single 0 (proj₂ c)
      rw [inertiaGroupAlgebraTrans_single, map_zero, hc]
    · intro i
      simp only [RingHom.comp_apply, diamondToInertiaAtDepth_X]
      exact inertiaGroupAlgebraTrans_inertiaGroupGen φ r p hab i
    · intro i
      simp only [RingHom.comp_apply, diamondToInertiaAtDepth_X,
        inertiaGroupAlgebraTrans_inertiaGroupGen]
      exact PowerSeriesAugmentation.isNilpotent_inertiaGroupGen p a hp hnil₂ i
  exact DFunLike.congr_fun heq f
/-- Canonical ring homomorphism lifting `DiamondEnvelope O r = MvPowerSeries (Fin r) O` into the
inverse limit `PatchedInverseLimit` of `InertiaGroupAlgebra (O_seq k) r p k`
(`\label{thm:pmf-diamond-cone-into-inverse-limit}`). -/
noncomputable def diamondEnvelopeToInverseLimit {O : Type*} [CommRing O]
    {O_seq : ℕ → Type u} [∀ k, CommRing (O_seq k)]
    (projO : ∀ k : ℕ, O →+* O_seq k) (coeffTrans : ∀ k : ℕ, O_seq (k + 1) →+* O_seq k)
    (hcomp : ∀ k : ℕ, (coeffTrans k).comp (projO (k + 1)) = projO k)
    (r p : ℕ) (hp : p.Prime) (hnil : ∀ k : ℕ, IsNilpotent (p : O_seq k)) :
    MvPowerSeries (Fin r) O →+*
      UltrafilterLimitRing.PatchedInverseLimit
        (M := fun k ↦ PowerSeriesAugmentation.InertiaGroupAlgebra (O_seq k) r p k)
        (fun k : ℕ ↦ inertiaGroupAlgebraTrans (coeffTrans k) r p (Nat.le_add_right k 1)) :=
  UltrafilterLimitRing.PatchedInverseLimit.liftRingHom
    (fun k ↦ inertiaGroupAlgebraTrans (coeffTrans k) r p (Nat.le_add_right k 1))
    (fun k ↦ diamondToInertiaAtDepth (projO k) r p k hp (hnil k))
    (fun k f ↦ inertiaGroupAlgebraTrans_diamondToInertiaAtDepth
      (projO (k + 1)) (projO k) (coeffTrans k) (hcomp k) r p (Nat.le_add_right k 1) hp
      (hnil (k + 1)) (hnil k) f)
end InertiaTowerTransitions
/-- An **inertia Taylor–Wiles–Kisin patching tower** over finite Artinian coefficient quotients
`O_seq k` and finite module quotients `M k` (`\label{def:pmf-inertia-patching-tower}`). -/
structure InertiaPatchingTower (O_seq : ℕ → Type u) (M : ℕ → Type v) (r p : ℕ) [Fact p.Prime]
    [∀ k, CommRing (O_seq k)] [∀ k, Finite (O_seq k)]
    [∀ k, AddCommGroup (M k)] [∀ k, Finite (M k)] where
  /-- Nilpotency of `(p : O_seq k)` in every Artinian quotient `O_seq k`. -/
  nilpotent_prime : ∀ k : ℕ, IsNilpotent (p : O_seq k)
  /-- Coefficient transition homomorphisms `O_seq (k + 1) →+* O_seq k`. -/
  coeffTrans : ∀ k : ℕ, O_seq (k + 1) →+* O_seq k
  /-- Module transition homomorphisms `M (k + 1) →+ M k`. -/
  trans : ∀ k : ℕ, M (k + 1) →+ M k
  /-- Level-`n` power-series inertia quotient action on `M k` at depth `k`. -/
  quotAction : ℕ → ∀ k : ℕ,
    (MvPowerSeries (Fin r) (O_seq k) ⧸
      PowerSeriesAugmentation.inertiaLevelIdeal (O_seq k) r p k) →+* AddMonoid.End (M k)
  /-- Semilinear transition compatibility for Taylor–Wiles levels `n ≥ k + 1`. -/
  comm_of_le : ∀ (k n : ℕ), k + 1 ≤ n →
    ∀ (q : MvPowerSeries (Fin r) (O_seq (k + 1)) ⧸
        PowerSeriesAugmentation.inertiaLevelIdeal (O_seq (k + 1)) r p (k + 1)) (x : M (k + 1)),
      trans k (quotAction n (k + 1) q x) =
        quotAction n k
          ((PowerSeriesAugmentation.quotientInertiaLevelIdealAlgEquiv
            (O_seq k) r p k Fact.out (nilpotent_prime k)).symm
            (inertiaGroupAlgebraTrans (coeffTrans k) r p (Nat.le_add_right k 1)
              ((PowerSeriesAugmentation.quotientInertiaLevelIdealAlgEquiv
                (O_seq (k + 1)) r p (k + 1) Fact.out (nilpotent_prime (k + 1))) q)))
          (trans k x)
namespace InertiaPatchingTower
variable {O_seq : ℕ → Type u} {M : ℕ → Type v} {r p : ℕ} [Fact p.Prime]
  [∀ k, CommRing (O_seq k)] [∀ k, Finite (O_seq k)]
  [∀ k, AddCommGroup (M k)] [∀ k, Finite (M k)]
/-- Transport of an `InertiaPatchingTower` across `quotientInertiaLevelIdealAlgEquiv` to a
`ProjectivePatchingTower` (`\label{def:pmf-inertia-patching-tower}`). -/
noncomputable def toProjectivePatchingTower (B : InertiaPatchingTower O_seq M r p) :
    UltrafilterLimitRing.ProjectivePatchingTower
      (fun k ↦ PowerSeriesAugmentation.InertiaGroupAlgebra (O_seq k) r p k) M where
  ringTrans k := inertiaGroupAlgebraTrans (B.coeffTrans k) r p (Nat.le_add_right k 1)
  trans := B.trans
  levelAction n k := (B.quotAction n k).comp
    (PowerSeriesAugmentation.quotientInertiaLevelIdealAlgEquiv
      (O_seq k) r p k Fact.out (B.nilpotent_prime k)).symm.toRingHom
  comm_of_le k n hkn s x := by
    let eqvSucc := PowerSeriesAugmentation.quotientInertiaLevelIdealAlgEquiv
      (O_seq (k + 1)) r p (k + 1) Fact.out (B.nilpotent_prime (k + 1))
    have hcomm := B.comm_of_le k n hkn (eqvSucc.symm s) x
    rw [eqvSucc.apply_symm_apply] at hcomm
    exact hcomm
/-- Hyperfilter-patched `InertiaGroupAlgebra (O_seq k) r p k`-module structure on `M k`
(`\label{def:pmf-inertia-patching-tower}`). -/
@[instance_reducible]
noncomputable def patchedInertiaModule (B : InertiaPatchingTower O_seq M r p) (k : ℕ) :
    Module (PowerSeriesAugmentation.InertiaGroupAlgebra (O_seq k) r p k) (M k) :=
  B.toProjectivePatchingTower.patchedModule k
/-- Inverse-limit `DiamondEnvelope O r`-module induced on `PatchedInverseLimit B.trans` via
`diamondEnvelopeToInverseLimit` (`\label{def:pmf-inertia-patching-tower}`). -/
@[instance_reducible] noncomputable def patchedDiamondLimitModule {O : Type*} [CommRing O]
    (B : InertiaPatchingTower O_seq M r p) (projO : ∀ k : ℕ, O →+* O_seq k)
    (hcomp : ∀ k : ℕ, (B.coeffTrans k).comp (projO (k + 1)) = projO k) :
    Module (MvPowerSeries (Fin r) O)
      (UltrafilterLimitRing.PatchedInverseLimit (fun k ↦ (B.trans k : M (k + 1) → M k))) :=
  Module.compHom
    (UltrafilterLimitRing.PatchedInverseLimit
      (fun k ↦ (B.toProjectivePatchingTower.trans k : M (k + 1) → M k)))
    ((@Module.toAddMonoidEnd _ _ _ _ B.toProjectivePatchingTower.limitModule).comp
      (diamondEnvelopeToInverseLimit projO B.coeffTrans hcomp r p Fact.out B.nilpotent_prime))
end InertiaPatchingTower
section InertiaPatchingTheorems
variable {O_seq : ℕ → Type u} {M : ℕ → Type v} {r p : ℕ} [Fact p.Prime]
  [∀ k, CommRing (O_seq k)] [∀ k, Finite (O_seq k)]
  [∀ k, AddCommGroup (M k)] [∀ k, Finite (M k)]
/-- Preservation of finite-rank freeness over `InertiaGroupAlgebra (O_seq k) r p k` under
`Filter.hyperfilter ℕ` (`\label{thm:pmf-inertia-patching-tower-properties}`). -/
theorem inertiaPatchingTower_patchedFree_of_level_bijective
    (B : InertiaPatchingTower O_seq M r p) (k d : ℕ)
    (b : ℕ → (Fin d → PowerSeriesAugmentation.InertiaGroupAlgebra (O_seq k) r p k) → M k)
    (hadd : ∀ n u v, b n (u + v) = b n u + b n v)
    (hsmul : ∀ n (s : PowerSeriesAugmentation.InertiaGroupAlgebra (O_seq k) r p k) u,
      b n (s • u) = B.toProjectivePatchingTower.levelAction n k s (b n u))
    {N₀ : ℕ} (hbij : ∀ n ≥ N₀, Function.Bijective (b n)) :
    @Module.Free (PowerSeriesAugmentation.InertiaGroupAlgebra (O_seq k) r p k) (M k) _ _
      (B.patchedInertiaModule k) :=
  B.toProjectivePatchingTower.patchedFree_of_level_bijective k d b hadd hsmul hbij
/-- Faithful Hecke quotient factorization at depth `k` along `Filter.hyperfilter ℕ` together with
eventual stabilization of `levelAction` (`\label{thm:pmf-inertia-patching-tower-properties}`). -/
theorem inertiaPatchingTower_faithful_hecke_quotient
    {R_k : Type*} [CommRing R_k] [Finite R_k] {T : ℕ → Type*} [∀ n, CommRing (T n)]
    (B : InertiaPatchingTower O_seq M r p) (k : ℕ)
    (q : ∀ n, R_k →+* T n) (act : ∀ n, T n →+* AddMonoid.End (M k)) {N₀ : ℕ}
    (hsurj : ∀ n ≥ N₀, Function.Surjective (q n))
    (hfaith : ∀ n ≥ N₀, Function.Injective (act n)) :
    let ρ := UltrafilterLimitRing.ultrafilterLimitRingHom (Filter.hyperfilter ℕ)
      (fun n ↦ (act n).comp (q n))
    let instMod := UltrafilterLimitRing.patchedQuotientModule ρ
    (∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ),
        B.toProjectivePatchingTower.levelAction n k =
          B.toProjectivePatchingTower.patchedAction k) ∧
      Function.Injective (RingHom.kerLift ρ) ∧
      (∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), Nonempty (T n ≃+* (R_k ⧸ RingHom.ker ρ))) ∧
      @FaithfulSMul (R_k ⧸ RingHom.ker ρ) (M k) instMod.toSMul := by
  rcases UltrafilterLimitRing.faithfulSMul_patchedQuotient_of_forall_ge q act hsurj hfaith with
    ⟨-, hinj, hevT, hfaithQ⟩
  exact ⟨B.toProjectivePatchingTower.eventually_levelAction_eq_patchedAction k,
    hinj, hevT, hfaithQ⟩
/-- Semilinear transition compatibility and Mittag-Leffler surjectivity of inverse-limit projections
for `InertiaPatchingTower` (`\label{thm:pmf-inertia-patching-tower-properties}`). -/
theorem inertiaPatchingTower_proj_surjective
    (B : InertiaPatchingTower O_seq M r p)
    (hcoeff : ∀ m : ℕ, Function.Surjective (B.coeffTrans m))
    (htrans : ∀ m : ℕ, Function.Surjective (B.trans m)) (k : ℕ) :
    (∀ (s : PowerSeriesAugmentation.InertiaGroupAlgebra (O_seq (k + 1)) r p (k + 1))
        (x : M (k + 1)),
      B.trans k (B.toProjectivePatchingTower.patchedAction (k + 1) s x) =
        B.toProjectivePatchingTower.patchedAction k
          (inertiaGroupAlgebraTrans (B.coeffTrans k) r p (Nat.le_add_right k 1) s)
          (B.trans k x)) ∧
    Function.Surjective
      (@UltrafilterLimitRing.PatchedInverseLimit.projRingHom
        (fun m ↦ PowerSeriesAugmentation.InertiaGroupAlgebra (O_seq m) r p m) _
        B.toProjectivePatchingTower.ringTrans k) ∧
    Function.Surjective
      (@UltrafilterLimitRing.PatchedInverseLimit.projAddMonoidHom M _ B.trans k) :=
  ⟨B.toProjectivePatchingTower.trans_patchedAction_comm k,
    B.toProjectivePatchingTower.projRingHom_surjective
      (fun m ↦ inertiaGroupAlgebraTrans_surjective (hcoeff m) r p (Nat.le_add_right m 1)) k,
    B.toProjectivePatchingTower.projAddMonoidHom_surjective htrans k⟩
end InertiaPatchingTheorems

/-! ### 2. Krull Dimension of $S_\infty$ and Patched Auslander–Buchsbaum Theory -/
section MvPowerSeriesKrullDim
private lemma maximalIdeal_mvPowerSeries_field_eq_ofList_X (k : Type*) [Field k] (r : ℕ) :
    Ideal.ofList (List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) k)) =
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) k) := by
  have hzero : Ideal.span {(0 : k)} = IsLocalRing.maximalIdeal k := by
    rw [Ideal.span_singleton_zero, IsLocalRing.maximalIdeal_eq_bot]
  rw [PowerSeriesAugmentation.maximalIdeal_eq_ofList_uniformizer_cons_X r hzero,
    Ideal.ofList_cons, map_zero, Ideal.span_singleton_zero, bot_sup_eq]
/-- Exact Krull dimension `ringKrullDim (MvPowerSeries (Fin r) k) = r` over any field `k`
(`\label{thm:pmf-mvpowerseries-krulldim}`). -/
theorem ringKrullDim_mvPowerSeries_of_field (k : Type*) [Field k] (r : ℕ) :
    ringKrullDim (MvPowerSeries (Fin r) k) = (r : WithBot ℕ∞) := by
  let rs := List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) k)
  have hadd := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular rs
    (PowerSeriesAugmentation.isRegular_X_list k r)
  have hquot : ringKrullDim (MvPowerSeries (Fin r) k ⧸ Ideal.ofList rs) = 0 := by
    rw [ringKrullDim_eq_of_ringEquiv (AuslanderBuchsbaumFree.maximalQuotientRingEquiv
      (maximalIdeal_mvPowerSeries_field_eq_ofList_X k r))]
    exact ringKrullDim_eq_zero_of_field (IsLocalRing.ResidueField (MvPowerSeries (Fin r) k))
  rw [hquot, List.length_ofFn, zero_add] at hadd
  exact hadd.symm
/-- Over `(O, (ϖ))` with `IsSMulRegular O ϖ`, `C ϖ :: List.ofFn X` is a maximal regular sequence on
`MvPowerSeries (Fin r) O` (`\label{thm:pmf-mvpowerseries-krulldim}`). -/
theorem isMaximalRegularSequence_mvPowerSeries_local {O : Type*} [CommRing O] [IsLocalRing O]
    (r : ℕ) {ϖ : O} (hϖ : Ideal.span {ϖ} = IsLocalRing.maximalIdeal O) (hreg : IsSMulRegular O ϖ) :
    AuslanderBuchsbaumFree.IsMaximalRegularSequence
      (MvPowerSeries (Fin r) O) (MvPowerSeries (Fin r) O)
      (MvPowerSeries.C ϖ :: List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O)) :=
  ⟨PowerSeriesAugmentation.isRegular_uniformizer_cons_X_of_mem_maximalIdeal r hreg
      (hϖ ▸ Ideal.subset_span rfl),
    (PowerSeriesAugmentation.maximalIdeal_eq_ofList_uniformizer_cons_X r hϖ).symm⟩
/-- Exact Krull dimension `ringKrullDim (MvPowerSeries (Fin r) O) = r + 1` over a Noetherian local
ring `(O, (ϖ))` with `IsSMulRegular O ϖ` (`\label{thm:pmf-mvpowerseries-krulldim}`). -/
theorem ringKrullDim_mvPowerSeries_of_maximalIdeal_span {O : Type*} [CommRing O]
    [IsNoetherianRing O] [IsLocalRing O] (r : ℕ) {ϖ : O}
    (hϖ : Ideal.span {ϖ} = IsLocalRing.maximalIdeal O) (hreg : IsSMulRegular O ϖ) :
    ringKrullDim (MvPowerSeries (Fin r) O) = ((r + 1 : ℕ) : WithBot ℕ∞) := by
  let hmaxSeq := isMaximalRegularSequence_mvPowerSeries_local r hϖ hreg
  have hadd := ringKrullDim_add_length_eq_ringKrullDim_of_isRegular _ hmaxSeq.toIsRegular
  have hquot : ringKrullDim (MvPowerSeries (Fin r) O ⧸
      Ideal.ofList (MvPowerSeries.C ϖ ::
        List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O))) = 0 := by
    rw [ringKrullDim_eq_of_ringEquiv
      (AuslanderBuchsbaumFree.maximalQuotientRingEquiv hmaxSeq.span_eq_maximalIdeal)]
    exact ringKrullDim_eq_zero_of_field (IsLocalRing.ResidueField (MvPowerSeries (Fin r) O))
  rw [hquot, List.length_cons, List.length_ofFn, zero_add] at hadd
  exact hadd.symm
/-- Over a Noetherian local domain `(O, (ϖ))` (`ϖ ≠ 0`), `MvPowerSeries (Fin r) O` is an integral
domain of Krull dimension `r + 1` (`\label{thm:pmf-mvpowerseries-krulldim}`). -/
theorem isDomain_and_ringKrullDim_mvPowerSeries_of_local_domain {O : Type*}
    [CommRing O] [IsDomain O] [IsNoetherianRing O] [IsLocalRing O] (r : ℕ) {ϖ : O}
    (hϖ : Ideal.span {ϖ} = IsLocalRing.maximalIdeal O) (hϖ_ne : ϖ ≠ 0) :
    IsDomain (MvPowerSeries (Fin r) O) ∧
      ringKrullDim (MvPowerSeries (Fin r) O) = ((r + 1 : ℕ) : WithBot ℕ∞) :=
  ⟨inferInstance,
    ringKrullDim_mvPowerSeries_of_maximalIdeal_span r hϖ fun _ _ hxy ↦ mul_left_cancel₀ hϖ_ne hxy⟩
end MvPowerSeriesKrullDim
section DiamondCoinvariantSpecialization
variable {O : Type*} [CommRing O] {r : ℕ} {M_inf ι : Type*} [AddCommGroup M_inf]
  [Module O M_inf] [Module (MvPowerSeries (Fin r) O) M_inf]
  [IsScalarTower O (MvPowerSeries (Fin r) O) M_inf]
/-- Scalar compatibility between `O` and `MvPowerSeries (Fin r) O ⧸ augIdeal O r`
(`\label{def:pmf-diamond-coinvariant-basis}`). -/
theorem augQuotientScalar_smul_eq
    (q : MvPowerSeries (Fin r) O ⧸ PowerSeriesAugmentation.augIdeal O r)
    (x : M_inf ⧸ (PowerSeriesAugmentation.augIdeal O r •
      (⊤ : Submodule (MvPowerSeries (Fin r) O) M_inf))) :
    (PowerSeriesAugmentation.quotientAugIdealAlgEquiv O r q) • x = q • x := by
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hmk : Ideal.Quotient.mk (PowerSeriesAugmentation.augIdeal O r) f =
      Ideal.Quotient.mk (PowerSeriesAugmentation.augIdeal O r)
        (MvPowerSeries.C (MvPowerSeries.constantCoeff f)) :=
    Ideal.Quotient.eq.mpr (by
      rw [PowerSeriesAugmentation.mem_augIdeal_iff, map_sub, MvPowerSeries.constantCoeff_C,
        sub_self])
  rw [PowerSeriesAugmentation.quotientAugIdealAlgEquiv_mk, hmk]
  change Submodule.Quotient.mk (MvPowerSeries.constantCoeff f • m) =
    Submodule.Quotient.mk (MvPowerSeries.C (MvPowerSeries.constantCoeff f) • m)
  congr 1
  exact (IsScalarTower.algebraMap_smul (MvPowerSeries (Fin r) O)
    (MvPowerSeries.constantCoeff f) m).symm
/-- Canonical `O`-module basis of `M_inf ⧸ (augIdeal O r • ⊤)` induced by an `S_∞`-basis `b`
(`\label{def:pmf-diamond-coinvariant-basis}`). -/
noncomputable def diamondCoinvariantBasis (b : Module.Basis ι (MvPowerSeries (Fin r) O) M_inf) :
    Module.Basis ι O
      (M_inf ⧸ (PowerSeriesAugmentation.augIdeal O r •
        (⊤ : Submodule (MvPowerSeries (Fin r) O) M_inf))) := by
  let bQ := AuslanderBuchsbaumFree.coinvariantBasis (PowerSeriesAugmentation.augIdeal O r) b
  let eAug := (PowerSeriesAugmentation.quotientAugIdealAlgEquiv O r).toRingEquiv
  refine Module.Basis.ofRepr
    { toFun := fun x ↦ Finsupp.mapRange eAug eAug.map_zero (bQ.repr x)
      invFun := fun l ↦ bQ.repr.symm (Finsupp.mapRange eAug.symm eAug.symm.map_zero l)
      left_inv := fun x ↦ by
        dsimp only
        have hfg : Finsupp.mapRange eAug.symm eAug.symm.map_zero
            (Finsupp.mapRange eAug eAug.map_zero (bQ.repr x)) = bQ.repr x := by
          ext i
          simp
        rw [hfg, bQ.repr.symm_apply_apply]
      right_inv := fun l ↦ by
        dsimp only
        rw [bQ.repr.apply_symm_apply]
        ext i
        simp
      map_add' := fun _ _ ↦ Finsupp.ext fun _ ↦ by simp
      map_smul' := fun c x ↦ Finsupp.ext fun i ↦ by
        have hc : c • x = (eAug.symm c) • x := by
          have hs := augQuotientScalar_smul_eq (M_inf := M_inf) (eAug.symm c) x
          have happ : PowerSeriesAugmentation.quotientAugIdealAlgEquiv O r (eAug.symm c) = c :=
            (PowerSeriesAugmentation.quotientAugIdealAlgEquiv O r).apply_symm_apply c
          rwa [happ] at hs
        rw [hc, bQ.repr.map_smul]
        simp [eAug] }
/-- The `i`-th `O`-basis vector of `diamondCoinvariantBasis b` is `Submodule.Quotient.mk (b i)`
(`\label{def:pmf-diamond-coinvariant-basis}`). -/
@[scoped simp]
theorem diamondCoinvariantBasis_apply (b : Module.Basis ι (MvPowerSeries (Fin r) O) M_inf)
    (i : ι) : diamondCoinvariantBasis b i = Submodule.Quotient.mk (b i) := by
  classical
  let eSymm := (PowerSeriesAugmentation.quotientAugIdealAlgEquiv O r).toRingEquiv.symm
  let bQ := AuslanderBuchsbaumFree.coinvariantBasis (PowerSeriesAugmentation.augIdeal O r) b
  change bQ.repr.symm (Finsupp.mapRange eSymm eSymm.map_zero (Finsupp.single i 1)) =
    Submodule.Quotient.mk (b i)
  rw [Finsupp.mapRange_single, map_one, Module.Basis.repr_symm_single, one_smul,
    AuslanderBuchsbaumFree.coinvariantBasis_apply]
/-- Coordinates in `diamondCoinvariantBasis b` extract `constantCoeff (b.repr m i)`
(`\label{def:pmf-diamond-coinvariant-basis}`). -/
@[scoped simp]
theorem diamondCoinvariantBasis_repr_mk (b : Module.Basis ι (MvPowerSeries (Fin r) O) M_inf)
    (m : M_inf) (i : ι) :
    (diamondCoinvariantBasis b).repr (Submodule.Quotient.mk m) i =
      MvPowerSeries.constantCoeff (b.repr m i) := by
  change PowerSeriesAugmentation.quotientAugIdealAlgEquiv O r
      ((AuslanderBuchsbaumFree.coinvariantBasis (PowerSeriesAugmentation.augIdeal O r) b).repr
        (Submodule.Quotient.mk m) i) = MvPowerSeries.constantCoeff (b.repr m i)
  rw [AuslanderBuchsbaumFree.coinvariantBasis_repr_mk,
    PowerSeriesAugmentation.quotientAugIdealAlgEquiv_mk]
private lemma finite_baseCoinvariant_of_finite [Module.Finite (MvPowerSeries (Fin r) O) M_inf] :
    Module.Finite O
      (M_inf ⧸ (PowerSeriesAugmentation.augIdeal O r •
        (⊤ : Submodule (MvPowerSeries (Fin r) O) M_inf))) := by
  let 𝔞 := PowerSeriesAugmentation.augIdeal O r
  let M₀ := M_inf ⧸ (𝔞 • (⊤ : Submodule (MvPowerSeries (Fin r) O) M_inf))
  have hfinQ : Module.Finite (MvPowerSeries (Fin r) O ⧸ 𝔞) M₀ :=
    AuslanderBuchsbaumFree.finite_coinvariant_of_finite 𝔞 M_inf
  obtain ⟨t, ht⟩ := (Module.finite_def (R := MvPowerSeries (Fin r) O ⧸ 𝔞) (M := M₀)).mp hfinQ
  refine (Module.finite_def (R := O) (M := M₀)).mpr ⟨t, eq_top_iff.mpr fun x _ ↦ ?_⟩
  have hxQ : x ∈ Submodule.span (MvPowerSeries (Fin r) O ⧸ 𝔞) (t : Set M₀) := ht ▸ Submodule.mem_top
  refine Submodule.span_induction (fun _ hy ↦ Submodule.subset_span hy) (Submodule.zero_mem _)
    (fun _ _ _ _ hu hv ↦ Submodule.add_mem _ hu hv) (fun q y _ hy ↦ ?_) hxQ
  rw [← augQuotientScalar_smul_eq q y]
  exact Submodule.smul_mem _ (PowerSeriesAugmentation.quotientAugIdealAlgEquiv O r q) hy
/-- Freeness over `O` and rank conservation of `M_inf ⧸ (augIdeal O r • ⊤)` when `M_inf` is free
over `MvPowerSeries (Fin r) O` (`\label{def:pmf-diamond-coinvariant-basis}`). -/
theorem free_and_finrank_baseCoinvariant_of_free
    [Module.Free (MvPowerSeries (Fin r) O) M_inf] :
    let M₀ := M_inf ⧸ (PowerSeriesAugmentation.augIdeal O r •
      (⊤ : Submodule (MvPowerSeries (Fin r) O) M_inf))
    Module.Free O M₀ ∧ Module.rank O M₀ = Module.rank (MvPowerSeries (Fin r) O) M_inf ∧
      Module.finrank O M₀ = Module.finrank (MvPowerSeries (Fin r) O) M_inf := by
  intro M₀
  let b := Module.Free.chooseBasis (MvPowerSeries (Fin r) O) M_inf
  have hfreeO : Module.Free O M₀ := Module.Free.of_basis (diamondCoinvariantBasis b)
  cases subsingleton_or_nontrivial O with
  | inl _ =>
    have _ : Subsingleton (MvPowerSeries (Fin r) O) :=
      ⟨fun _ _ ↦ MvPowerSeries.ext fun _ ↦ Subsingleton.elim _ _⟩
    have hrk : Module.rank O M₀ = Module.rank (MvPowerSeries (Fin r) O) M_inf := by
      rw [rank_subsingleton, rank_subsingleton]
    exact ⟨hfreeO, hrk, by simp only [Module.finrank, hrk]⟩
  | inr _ =>
    have hrk : Module.rank O M₀ = Module.rank (MvPowerSeries (Fin r) O) M_inf := by
      rw [← (diamondCoinvariantBasis b).mk_eq_rank'', ← b.mk_eq_rank'']
    exact ⟨hfreeO, hrk, by simp only [Module.finrank, hrk]⟩
end DiamondCoinvariantSpecialization
section DiamondEnvelopeAuslanderBuchsbaum
variable {O : Type*} [CommRing O] [IsNoetherianRing O] [IsLocalRing O] {r : ℕ}
  {M_inf : Type*} [AddCommGroup M_inf] [Module O M_inf]
  [Module (MvPowerSeries (Fin r) O) M_inf] [IsScalarTower O (MvPowerSeries (Fin r) O) M_inf]
  [Module.Finite (MvPowerSeries (Fin r) O) M_inf]
/-- **End-to-End Diamond Envelope Auslander–Buchsbaum Freeness, Flatness, and Base Specialization**
(`\label{thm:pmf-diamond-envelope-free-flat}`, Diamond 1997, Proposition 2.1 and Theorem 2.4). -/
theorem diamond_envelope_free_and_flat_of_regular_sequence
    {ϖ : O} (hϖ : Ideal.span {ϖ} = IsLocalRing.maximalIdeal O)
    (hreg : RingTheory.Sequence.IsRegular M_inf
      (MvPowerSeries.C ϖ :: List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O))) :
    Module.Free (MvPowerSeries (Fin r) O) M_inf ∧ Module.Flat (MvPowerSeries (Fin r) O) M_inf ∧
      Module.FaithfullyFlat (MvPowerSeries (Fin r) O) M_inf ∧
      FaithfulSMul (MvPowerSeries (Fin r) O) M_inf ∧
      Module.annihilator (MvPowerSeries (Fin r) O) M_inf = ⊥ ∧
      Module.Free O
        (M_inf ⧸ (PowerSeriesAugmentation.augIdeal O r •
          (⊤ : Submodule (MvPowerSeries (Fin r) O) M_inf))) ∧
      Module.finrank O
        (M_inf ⧸ (PowerSeriesAugmentation.augIdeal O r •
          (⊤ : Submodule (MvPowerSeries (Fin r) O) M_inf))) =
        Module.finrank (MvPowerSeries (Fin r) O) M_inf := by
  have hmax := (PowerSeriesAugmentation.maximalIdeal_eq_ofList_uniformizer_cons_X r hϖ).symm
  have hfree : Module.Free (MvPowerSeries (Fin r) O) M_inf :=
    AuslanderBuchsbaumFree.free_of_maximal_regular_sequence hmax hreg
  rcases free_and_finrank_baseCoinvariant_of_free (O := O) (r := r) (M_inf := M_inf) with
    ⟨hfreeO, -, hfinrankO⟩
  exact ⟨hfree, AuslanderBuchsbaumFree.flat_of_maximal_regular_sequence hmax hreg,
    AuslanderBuchsbaumFree.faithfullyFlat_of_maximal_regular_sequence hmax hreg,
    AuslanderBuchsbaumFree.faithfulSMul_of_maximal_regular_sequence hmax hreg,
    AuslanderBuchsbaumFree.annihilator_eq_bot_of_maximal_regular_sequence hmax hreg,
    hfreeO, hfinrankO⟩
/-- Base-level `O`-finiteness, freeness, flatness, scalar faithfulness, and residual vector-space
`finrank` identity (`\label{thm:pmf-diamond-envelope-free-flat}`). -/
theorem diamond_envelope_coinvariant_finite_free_faithful
    {ϖ : O} (hϖ : Ideal.span {ϖ} = IsLocalRing.maximalIdeal O)
    (hreg : RingTheory.Sequence.IsRegular M_inf
      (MvPowerSeries.C ϖ :: List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O))) :
    let M_base := M_inf ⧸ (PowerSeriesAugmentation.augIdeal O r •
      (⊤ : Submodule (MvPowerSeries (Fin r) O) M_inf))
    Module.Finite O M_base ∧ Module.Free O M_base ∧ Module.Flat O M_base ∧
      FaithfulSMul O M_base ∧ Module.annihilator O M_base = ⊥ ∧
      Module.finrank O M_base =
        Module.finrank
          (MvPowerSeries (Fin r) O ⧸ IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) O))
          (M_inf ⧸ (IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) O) •
            (⊤ : Submodule (MvPowerSeries (Fin r) O) M_inf))) := by
  intro M_base
  rcases diamond_envelope_free_and_flat_of_regular_sequence hϖ hreg with
    ⟨hfreeS, -, -, -, -, hfreeO, hrankO⟩
  have haug_lt : PowerSeriesAugmentation.augIdeal O r < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have hone : (1 : MvPowerSeries (Fin r) O) ∈ PowerSeriesAugmentation.augIdeal O r :=
      htop ▸ Submodule.mem_top
    rw [PowerSeriesAugmentation.mem_augIdeal_iff, MvPowerSeries.constantCoeff_one] at hone
    exact one_ne_zero hone
  have hntM : Nontrivial M_inf := hreg.nontrivial
  have hnt_base : Nontrivial M_base :=
    AuslanderBuchsbaumFree.nontrivial_coinvariant_of_free_of_lt_top haug_lt M_inf
  have hfaithO : FaithfulSMul O M_base := DeformationHeckeIso.faithfulSMul_of_free_of_nontrivial
  have hmax_lt := (IsLocalRing.maximalIdeal.isMaximal (MvPowerSeries (Fin r) O)).lt_top
  exact ⟨finite_baseCoinvariant_of_finite (O := O) (r := r) (M_inf := M_inf), hfreeO,
    inferInstance, hfaithO, Module.annihilator_eq_bot.mpr hfaithO,
    hrankO.trans (AuslanderBuchsbaumFree.finrank_coinvariant_eq_of_lt_top hmax_lt M_inf).symm⟩
end DiamondEnvelopeAuslanderBuchsbaum
section DiamondEnvelopeHomological
variable {O : Type u} [CommRing O] [IsNoetherianRing O] [IsLocalRing O] (r : ℕ)
  {M_inf : Type u} [AddCommGroup M_inf] [Module (MvPowerSeries (Fin r) O) M_inf]
  [Module.Finite (MvPowerSeries (Fin r) O) M_inf]
/-- Homological Auslander–Buchsbaum projective-dimension formulas over `DiamondEnvelope O r`
(`\label{cor:pmf-diamond-envelope-homological-iff}`). -/
theorem diamond_envelope_projectiveDimension_and_fiber
    {ϖ : O} (hϖ : Ideal.span {ϖ} = IsLocalRing.maximalIdeal O)
    (hreg : RingTheory.Sequence.IsRegular M_inf
      (MvPowerSeries.C ϖ :: List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O))) :
    CategoryTheory.projectiveDimension (ModuleCat.of (MvPowerSeries (Fin r) O) M_inf) = 0 ∧
      CategoryTheory.projectiveDimension
        (ModuleCat.of (MvPowerSeries (Fin r) O)
          (M_inf ⧸ (IsLocalRing.maximalIdeal (MvPowerSeries (Fin r) O) •
            (⊤ : Submodule (MvPowerSeries (Fin r) O) M_inf)))) = (r + 1 : ℕ) := by
  have hmax := (PowerSeriesAugmentation.maximalIdeal_eq_ofList_uniformizer_cons_X r hϖ).symm
  have hpf := AuslanderBuchsbaumFree.projectiveDimension_residue_fiber_eq_length hmax hreg
  rw [List.length_cons, List.length_ofFn] at hpf
  exact ⟨AuslanderBuchsbaumFree.projectiveDimension_eq_zero_of_maximal_regular_sequence hmax hreg,
    hpf⟩
/-- Complete equivalence over `DiamondEnvelope O r`: `C ϖ :: List.ofFn X` is `M_inf`-regular iff
`M_inf` is free over `MvPowerSeries (Fin r) O` and nontrivial
(`\label{cor:pmf-diamond-envelope-homological-iff}`). -/
theorem isRegular_uniformizer_cons_X_iff_free_and_nontrivial
    {ϖ : O} (hϖ : Ideal.span {ϖ} = IsLocalRing.maximalIdeal O) (hϖ_reg : IsSMulRegular O ϖ) :
    RingTheory.Sequence.IsRegular M_inf
        (MvPowerSeries.C ϖ :: List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O)) ↔
      Module.Free (MvPowerSeries (Fin r) O) M_inf ∧ Nontrivial M_inf := by
  let hmaxSeq := isMaximalRegularSequence_mvPowerSeries_local r hϖ hϖ_reg
  exact AuslanderBuchsbaumFree.isRegular_iff_free_and_nontrivial_of_maximal_regular_ring
    hmaxSeq.span_eq_maximalIdeal hmaxSeq.toIsRegular
end DiamondEnvelopeHomological

/-! ### 3. End-to-End $R_\infty \simeq T_\infty$ and $R_{\mathcal{S}} \simeq T_{\mathcal{S}}$ -/
section PatchedMvPowerSeriesIsomorphism
variable {O R_inf T_inf M_inf : Type*}
  [CommRing O] [IsNoetherianRing O] [IsLocalRing O]
  [CommRing R_inf] [CommRing T_inf] [Algebra O R_inf] [Algebra O T_inf]
  [AddCommGroup M_inf] [Module R_inf M_inf] [Module T_inf M_inf]
  [Module.Finite T_inf M_inf] [FaithfulSMul T_inf M_inf]
/-- Lower bound `r + 1 ≤ Module.supportDim A_inf M_inf` under `M_inf`-regularity
(`\label{thm:pmf-patched-mvpowerseries-iso}`). -/
theorem supportDim_ge_of_diamond_regular_sequence
    {A_inf : Type*} [CommRing A_inf] [Algebra O A_inf] [Module A_inf M_inf]
    (r : ℕ) {ϖ : O} (hϖ : Ideal.span {ϖ} = IsLocalRing.maximalIdeal O)
    [Algebra (MvPowerSeries (Fin r) O) T_inf] [Module.Finite (MvPowerSeries (Fin r) O) T_inf]
    [Module (MvPowerSeries (Fin r) O) M_inf] [IsScalarTower (MvPowerSeries (Fin r) O) T_inf M_inf]
    (tower : DeformationHeckeIso.PatchedDeformationHeckeTower O A_inf R_inf T_inf M_inf)
    (hreg : RingTheory.Sequence.IsRegular M_inf
      (MvPowerSeries.C ϖ :: List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O))) :
    ((r + 1 : ℕ) : WithBot ℕ∞) ≤ Module.supportDim A_inf M_inf := by
  let rs := MvPowerSeries.C ϖ :: List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O)
  have hjac := AuslanderBuchsbaumFree.mem_jacobson_of_ofList_eq_maximalIdeal
    (PowerSeriesAugmentation.maximalIdeal_eq_ofList_uniformizer_cons_X r hϖ).symm
  have hlen : (rs.length : WithBot ℕ∞) = ((r + 1 : ℕ) : WithBot ℕ∞) := by
    rw [List.length_cons, List.length_ofFn]
  rw [← hlen, tower.supportDim_A_eq_T]
  exact DeformationHeckeIso.le_supportDim_of_isRegular_jacobson_finite_algebra
    (S := MvPowerSeries (Fin r) O) (A := T_inf) rs hreg hjac
section DomainEnvelope
variable [IsDomain O] {g r : ℕ} [Module (MvPowerSeries (Fin g) O) M_inf]
  [Algebra (MvPowerSeries (Fin r) O) T_inf] [Module.Finite (MvPowerSeries (Fin r) O) T_inf]
  [Module (MvPowerSeries (Fin r) O) M_inf] [IsScalarTower (MvPowerSeries (Fin r) O) T_inf M_inf]
/-- Automatic bound `r ≤ g` from `MvPowerSeries (Fin r) O`-depth `r + 1`
(`\label{thm:pmf-patched-mvpowerseries-iso}`). -/
theorem r_le_g_of_diamond_patched_regular_sequence {ϖ : O}
    (hϖ : Ideal.span {ϖ} = IsLocalRing.maximalIdeal O) (hϖ_ne : ϖ ≠ 0)
    (tower : DeformationHeckeIso.PatchedDeformationHeckeTower
      O (MvPowerSeries (Fin g) O) R_inf T_inf M_inf)
    (hreg : RingTheory.Sequence.IsRegular M_inf
      (MvPowerSeries.C ϖ :: List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O))) :
    r ≤ g := by
  have hsup := supportDim_ge_of_diamond_regular_sequence r hϖ tower hreg
  have hkrull := (isDomain_and_ringKrullDim_mvPowerSeries_of_local_domain g hϖ hϖ_ne).2
  have htot : ((r + 1 : ℕ) : WithBot ℕ∞) ≤ ((g + 1 : ℕ) : WithBot ℕ∞) :=
    hsup.trans ((Module.supportDim_le_ringKrullDim (MvPowerSeries (Fin g) O) M_inf).trans
      (le_of_eq hkrull))
  have hnat : r + 1 ≤ g + 1 := by exact_mod_cast htot
  omega
/-- Presentation isomorphism `MvPowerSeries (Fin g) O ≃ₐ[O] R_inf` when `g ≤ r`
(`\label{thm:pmf-patched-mvpowerseries-iso}`). -/
noncomputable def diamondEnvelopePresEquiv {ϖ : O}
    (hϖ : Ideal.span {ϖ} = IsLocalRing.maximalIdeal O) (hϖ_ne : ϖ ≠ 0)
    (tower : DeformationHeckeIso.PatchedDeformationHeckeTower
      O (MvPowerSeries (Fin g) O) R_inf T_inf M_inf) (hgr : g ≤ r)
    (hreg : RingTheory.Sequence.IsRegular M_inf
      (MvPowerSeries.C ϖ :: List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O))) :
    MvPowerSeries (Fin g) O ≃ₐ[O] R_inf :=
  have hkrull := (isDomain_and_ringKrullDim_mvPowerSeries_of_local_domain g hϖ hϖ_ne).2
  have hle : ((g + 1 : ℕ) : WithBot ℕ∞) ≤ ((r + 1 : ℕ) : WithBot ℕ∞) := by
    exact_mod_cast Nat.add_le_add_right hgr 1
  DeformationHeckeIso.presEquiv tower hkrull
    (hle.trans (supportDim_ge_of_diamond_regular_sequence r hϖ tower hreg))
/-- Patched modularity isomorphism `R_inf ≃ₐ[O] T_inf` when `g ≤ r`
(`\label{thm:pmf-patched-mvpowerseries-iso}`). -/
noncomputable def diamondEnvelopeHeckeEquiv {ϖ : O}
    (hϖ : Ideal.span {ϖ} = IsLocalRing.maximalIdeal O) (hϖ_ne : ϖ ≠ 0)
    (tower : DeformationHeckeIso.PatchedDeformationHeckeTower
      O (MvPowerSeries (Fin g) O) R_inf T_inf M_inf) (hgr : g ≤ r)
    (hreg : RingTheory.Sequence.IsRegular M_inf
      (MvPowerSeries.C ϖ :: List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O))) :
    R_inf ≃ₐ[O] T_inf :=
  have hkrull := (isDomain_and_ringKrullDim_mvPowerSeries_of_local_domain g hϖ hϖ_ne).2
  have hle : ((g + 1 : ℕ) : WithBot ℕ∞) ≤ ((r + 1 : ℕ) : WithBot ℕ∞) := by
    exact_mod_cast Nat.add_le_add_right hgr 1
  DeformationHeckeIso.patchedDeformationHeckeAlgEquiv tower hkrull
    (hle.trans (supportDim_ge_of_diamond_regular_sequence r hϖ tower hreg))
/-- **Patched Power-Series Presentation and Hecke Isomorphism Theorem**
(`\label{thm:pmf-patched-mvpowerseries-iso}`, Taylor–Wiles 1995, §3; Diamond 1997, Theorem 2.4). -/
theorem diamond_patched_mvPowerSeries_isomorphism {ϖ : O}
    (hϖ : Ideal.span {ϖ} = IsLocalRing.maximalIdeal O) (hϖ_ne : ϖ ≠ 0)
    (tower : DeformationHeckeIso.PatchedDeformationHeckeTower
      O (MvPowerSeries (Fin g) O) R_inf T_inf M_inf) (hgr : g ≤ r)
    (hreg : RingTheory.Sequence.IsRegular M_inf
      (MvPowerSeries.C ϖ :: List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O))) :
    g = r ∧ Module.Free (MvPowerSeries (Fin r) O) M_inf ∧
      Module.annihilator R_inf M_inf = ⊥ ∧ Function.Bijective tower.pres ∧
      Function.Bijective tower.modMap ∧ (IsDomain R_inf ∧ IsDomain T_inf) := by
  have hge : g = r := le_antisymm hgr (r_le_g_of_diamond_patched_regular_sequence hϖ hϖ_ne
    tower hreg)
  have hfinS : Module.Finite (MvPowerSeries (Fin r) O) M_inf :=
    Module.Finite.trans (R := MvPowerSeries (Fin r) O) T_inf M_inf
  have hfreeS := AuslanderBuchsbaumFree.free_of_maximal_regular_sequence
    (PowerSeriesAugmentation.maximalIdeal_eq_ofList_uniformizer_cons_X r hϖ).symm hreg
  have hkrull := (isDomain_and_ringKrullDim_mvPowerSeries_of_local_domain g hϖ hϖ_ne).2
  have hdim_g : ((g + 1 : ℕ) : WithBot ℕ∞) ≤ Module.supportDim (MvPowerSeries (Fin g) O) M_inf :=
    (show ((g + 1 : ℕ) : WithBot ℕ∞) = ((r + 1 : ℕ) : WithBot ℕ∞) by rw [hge]).trans_le
      (supportDim_ge_of_diamond_regular_sequence r hϖ tower hreg)
  rcases DeformationHeckeIso.patched_presentation_and_hecke_bijective tower hkrull hdim_g with
    ⟨-, -, -, hbij_pres, hbij_mod, hannR⟩
  exact ⟨hge, hfreeS, hannR, hbij_pres, hbij_mod,
    ⟨DeformationHeckeIso.patched_isDomain_R_inf tower hkrull hdim_g,
      DeformationHeckeIso.patched_isDomain_T_inf tower hkrull hdim_g⟩⟩
end DomainEnvelope
end PatchedMvPowerSeriesIsomorphism
section BaseLevelModularitySynthesis
/-- Multivariable cyclic `BaseSpecializationTower` for `MvPowerSeries (Fin r) O` modulo
`augIdeal O r` (`\label{def:pmf-multivariable-base-specializations}`). -/
noncomputable def mvPowerSeriesCyclicSpecialization (O : Type*) [CommRing O] (r : ℕ) :
    DeformationHeckeIso.BaseSpecializationTower
      O (MvPowerSeries (Fin r) O) O O (MvPowerSeries (Fin r) O) O := by
  let 𝔞 := PowerSeriesAugmentation.augIdeal O r
  let qEquiv := PowerSeriesAugmentation.quotientAugIdealAlgEquiv O r
  have heq : 𝔞 • (⊤ : Submodule (MvPowerSeries (Fin r) O) (MvPowerSeries (Fin r) O)) = 𝔞 := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  exact
    { augIdeal := 𝔞, quotEquiv := qEquiv, baseModMap := AlgHom.id O O
      baseModMap_surjective := Function.surjective_id, baseModMap_smul := fun _ _ ↦ rfl
      coinvEquiv := (Submodule.quotEquivOfEq _ _ heq).toAddEquiv.trans
        qEquiv.toRingEquiv.toAddEquiv
      coinvEquiv_smul := fun q x ↦ by
        obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective q
        obtain ⟨g, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        exact map_mul MvPowerSeries.constantCoeff f g }
/-- Multivariable multiplicity-`d` `BaseSpecializationTower` on `Fin d → MvPowerSeries (Fin r) O`
and `Fin d → O` modulo `augIdeal O r` (`\label{def:pmf-multivariable-base-specializations}`). -/
noncomputable def mvPowerSeriesPiSpecialization (O : Type*) [CommRing O] (r d : ℕ) [NeZero d] :
    DeformationHeckeIso.BaseSpecializationTower
      O (MvPowerSeries (Fin r) O) O O (Fin d → MvPowerSeries (Fin r) O) (Fin d → O) := by
  let qEquiv := PowerSeriesAugmentation.quotientAugIdealAlgEquiv O r
  let linEquiv := (diamondCoinvariantBasis
    (Pi.basisFun (MvPowerSeries (Fin r) O) (Fin d))).equivFun
  exact
    { augIdeal := PowerSeriesAugmentation.augIdeal O r, quotEquiv := qEquiv
      baseModMap := AlgHom.id O O, baseModMap_surjective := Function.surjective_id
      baseModMap_smul := fun _ _ ↦ rfl, coinvEquiv := linEquiv.toAddEquiv
      coinvEquiv_smul := fun q x ↦ by
        rw [← augQuotientScalar_smul_eq q x]
        exact linEquiv.map_smul (qEquiv q) x }
/-- Base-level modularity lifting in the free/cyclic regime: `R_S ≃ₐ[O] T_S` and freeness over `T_S`
(`\label{thm:pmf-end-to-end-base-modularity}`, Taylor–Wiles 1995, Theorem 1). -/
theorem diamond_base_free_modularity_lifting {O R_inf R_S T_S M_inf M_S : Type*}
    [CommRing O] [CommRing R_inf] [CommRing R_S] [CommRing T_S]
    [Algebra O R_inf] [Algebra O R_S] [Algebra O T_S]
    [AddCommGroup M_inf] [Module R_inf M_inf] [Module.Free R_inf M_inf] [Nontrivial M_inf]
    [AddCommGroup M_S] [Module R_S M_S] [Module T_S M_S] [FaithfulSMul T_S M_S]
    (spec : DeformationHeckeIso.BaseSpecializationTower O R_inf R_S T_S M_inf M_S)
    [Nontrivial (R_inf ⧸ spec.augIdeal)] :
    Nontrivial M_S ∧ Module.Free R_S M_S ∧ Module.Free T_S M_S ∧
      FaithfulSMul R_S M_S ∧ Function.Bijective spec.baseModMap ∧ Nonempty (R_S ≃ₐ[O] T_S) := by
  rcases DeformationHeckeIso.base_level_free_and_ker_eq_bot spec with
    ⟨hnt, hfreeR, hfaithR, -, hbij⟩
  exact ⟨hnt, hfreeR, DeformationHeckeIso.base_level_free_T_S_of_free spec, hfaithR, hbij,
    ⟨DeformationHeckeIso.baseLevelFreeAlgEquiv spec⟩⟩
section MultiplicityAndSelmerCapstone
variable {O R_inf T_inf R_S T_S M_inf M_S : Type*}
  [CommRing O] [IsDomain O] [IsNoetherianRing O] [IsLocalRing O]
  [CommRing R_inf] [CommRing T_inf] [CommRing R_S] [CommRing T_S]
  [Algebra O R_inf] [Algebra O T_inf] [Algebra O R_S] [Algebra O T_S]
  [AddCommGroup M_inf] [Module R_inf M_inf] [Module T_inf M_inf]
  [Module.Finite T_inf M_inf] [FaithfulSMul T_inf M_inf]
  [AddCommGroup M_S] [Module R_S M_S] [Module T_S M_S] [FaithfulSMul T_S M_S]
  {g r : ℕ} [Module (MvPowerSeries (Fin g) O) M_inf]
  [Algebra (MvPowerSeries (Fin r) O) T_inf] [Module.Finite (MvPowerSeries (Fin r) O) T_inf]
  [Module (MvPowerSeries (Fin r) O) M_inf] [IsScalarTower (MvPowerSeries (Fin r) O) T_inf M_inf]
/-- Combined patched and base-level `O`-algebra isomorphisms when `IsReduced R_S`
(`\label{thm:pmf-end-to-end-base-modularity}`). -/
noncomputable def diamondEnvelopeToBaseAlgEquiv [IsReduced R_S]
    {ϖ : O} (hϖ : Ideal.span {ϖ} = IsLocalRing.maximalIdeal O) (hϖ_ne : ϖ ≠ 0)
    (tower : DeformationHeckeIso.PatchedDeformationHeckeTower
      O (MvPowerSeries (Fin g) O) R_inf T_inf M_inf)
    (spec : DeformationHeckeIso.BaseSpecializationTower O R_inf R_S T_S M_inf M_S) (hgr : g ≤ r)
    (hreg : RingTheory.Sequence.IsRegular M_inf
      (MvPowerSeries.C ϖ :: List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O))) :
    (MvPowerSeries (Fin g) O ≃ₐ[O] R_inf) × (R_inf ≃ₐ[O] T_inf) × (R_S ≃ₐ[O] T_S) := by
  have hkrull := (isDomain_and_ringKrullDim_mvPowerSeries_of_local_domain g hϖ hϖ_ne).2
  have hle : ((g + 1 : ℕ) : WithBot ℕ∞) ≤ ((r + 1 : ℕ) : WithBot ℕ∞) := by
    exact_mod_cast Nat.add_le_add_right hgr 1
  have hdim_g := hle.trans (supportDim_ge_of_diamond_regular_sequence r hϖ tower hreg)
  let pairEquiv := DeformationHeckeIso.diamondPatchedToBaseAlgEquiv tower spec hkrull hdim_g
  exact (diamondEnvelopePresEquiv hϖ hϖ_ne tower hgr hreg, pairEquiv.1, pairEquiv.2)
/-- **Diamond's General Multiplicity Nilradical and Reduced Modularity Lifting Theorem**
(`\label{thm:pmf-end-to-end-base-modularity}`, Diamond 1997, Theorem 2.4). -/
theorem diamond_end_to_end_modularity_lifting
    {ϖ : O} (hϖ : Ideal.span {ϖ} = IsLocalRing.maximalIdeal O) (hϖ_ne : ϖ ≠ 0)
    (tower : DeformationHeckeIso.PatchedDeformationHeckeTower
      O (MvPowerSeries (Fin g) O) R_inf T_inf M_inf)
    (spec : DeformationHeckeIso.BaseSpecializationTower O R_inf R_S T_S M_inf M_S) (hgr : g ≤ r)
    (hreg : RingTheory.Sequence.IsRegular M_inf
      (MvPowerSeries.C ϖ :: List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O))) :
    g = r ∧ Nonempty (MvPowerSeries (Fin g) O ≃ₐ[O] R_inf) ∧ Nonempty (R_inf ≃ₐ[O] T_inf) ∧
      RingHom.ker spec.baseModMap.toRingHom ≤ nilradical R_S ∧
      Nonempty ((R_S ⧸ nilradical R_S) ≃ₐ[O] (T_S ⧸ nilradical T_S)) ∧
      (IsReduced R_S → Nonempty (R_S ≃ₐ[O] T_S)) := by
  rcases diamond_patched_mvPowerSeries_isomorphism hϖ hϖ_ne tower hgr hreg with
    ⟨hge, -, hannR, -, -, -⟩
  have hfinR : Module.Finite R_inf M_inf := tower.finite_R_inf
  refine ⟨hge, ⟨diamondEnvelopePresEquiv hϖ hϖ_ne tower hgr hreg⟩,
    ⟨diamondEnvelopeHeckeEquiv hϖ hϖ_ne tower hgr hreg⟩,
    DeformationHeckeIso.ker_baseModMap_le_nilradical spec hannR,
    ⟨DeformationHeckeIso.baseLevelNilradicalQuotAlgEquiv spec hannR⟩, fun hred ↦ ?_⟩
  have hredInst : IsReduced R_S := hred
  exact ⟨DeformationHeckeIso.baseLevelAlgEquiv spec hannR⟩
section SelmerComplexVars
variable {k Places H1Glob H1DualGlob : Type*} [Field k] [Fintype Places] [DecidableEq Places]
  [AddCommGroup H1Glob] [Module k H1Glob] [FiniteDimensional k H1Glob]
  [AddCommGroup H1DualGlob] [Module k H1DualGlob] [FiniteDimensional k H1DualGlob]
  {H1Loc H1DualLoc : Places → Type*}
  [∀ v, AddCommGroup (H1Loc v)] [∀ v, Module k (H1Loc v)] [∀ v, FiniteDimensional k (H1Loc v)]
  [∀ v, AddCommGroup (H1DualLoc v)] [∀ v, Module k (H1DualLoc v)]
  [∀ v, FiniteDimensional k (H1DualLoc v)]
/-- **Balanced Greenberg–Wiles to Power-Series Envelope Dimension Match**
(`\label{thm:pmf-balanced-selmer-envelope-bridge}`, Taylor–Wiles 1995, §1 & §3; Diamond 1997, §2).
-/
theorem taylor_wiles_balanced_envelope_dimension_match
    (sys : GreenbergWilesDuality.PoitouTateLocalizationComplex
      k Places H1Glob H1DualGlob H1Loc H1DualLoc)
    (L : ∀ v : Places, Submodule k (H1Loc v)) (Q : Finset Places)
    (hSel : Module.finrank k (GreenbergWilesDuality.selmerSubspace sys L) = r)
    (hDualSel : Module.finrank k (GreenbergWilesDuality.dualSelmerSubspace sys L) = r)
    (hCard : Q.card = r) (hH : ∀ q ∈ Q, Module.finrank k (H1Loc q) = 2)
    (hL : ∀ q ∈ Q, Module.finrank k (L q) = 1)
    (hKill : GreenbergWilesDuality.dualSelmerSubspace sys
      (GreenbergWilesDuality.relaxAtFinset L Q) = ⊥)
    {ϖ : O} (hϖ : Ideal.span {ϖ} = IsLocalRing.maximalIdeal O) (hϖ_ne : ϖ ≠ 0) :
    let g₀ := Module.finrank k
      (GreenbergWilesDuality.selmerSubspace sys (GreenbergWilesDuality.relaxAtFinset L Q))
    g₀ = r ∧ g₀ = Q.card ∧ IsDomain (MvPowerSeries (Fin g₀) O) ∧
      ringKrullDim (MvPowerSeries (Fin g₀) O) = ((r + 1 : ℕ) : WithBot ℕ∞) ∧
      ringKrullDim (MvPowerSeries (Fin g₀) O) =
        ((MvPowerSeries.C ϖ ::
          List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O)).length : WithBot ℕ∞) := by
  intro g₀
  rcases GreenbergWilesDuality.balanced_minimal_coincidence sys L Q hSel hDualSel hCard hH hL hKill
    with ⟨hgr, hgQ⟩
  have hg_eq : g₀ = r := hgr
  rcases isDomain_and_ringKrullDim_mvPowerSeries_of_local_domain g₀ hϖ hϖ_ne with ⟨hdom, hdim⟩
  have hdim_r : ringKrullDim (MvPowerSeries (Fin g₀) O) = ((r + 1 : ℕ) : WithBot ℕ∞) :=
    hdim.trans (by rw [hg_eq])
  have hlen : (MvPowerSeries.C ϖ ::
      List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O)).length = r + 1 := by
    rw [List.length_cons, List.length_ofFn]
  exact ⟨hg_eq, hgQ, hdom, hdim_r, hdim_r.trans (by rw [hlen])⟩
/-- **Balanced Selmer Taylor--Wiles Patched Module Freeness Theorem**
(`\label{thm:pmf-balanced-selmer-modularity-capstone}`). -/
theorem balanced_selmer_taylorWiles_patched_freeness
    (sys : GreenbergWilesDuality.PoitouTateLocalizationComplex
      k Places H1Glob H1DualGlob H1Loc H1DualLoc)
    (L : ∀ v : Places, Submodule k (H1Loc v)) (Q : Finset Places)
    (hSel : Module.finrank k (GreenbergWilesDuality.selmerSubspace sys L) = r)
    (hDualSel : Module.finrank k (GreenbergWilesDuality.dualSelmerSubspace sys L) = r)
    (hCard : Q.card = r) (hH : ∀ q ∈ Q, Module.finrank k (H1Loc q) = 2)
    (hL : ∀ q ∈ Q, Module.finrank k (L q) = 1)
    (hKill : GreenbergWilesDuality.dualSelmerSubspace sys
      (GreenbergWilesDuality.relaxAtFinset L Q) = ⊥)
    (hg_def : g = Module.finrank k
      (GreenbergWilesDuality.selmerSubspace sys (GreenbergWilesDuality.relaxAtFinset L Q)))
    [IsReduced R_S] [Module O M_inf] [IsScalarTower O (MvPowerSeries (Fin r) O) M_inf]
    {ϖ : O} (hϖ : Ideal.span {ϖ} = IsLocalRing.maximalIdeal O) (hϖ_ne : ϖ ≠ 0)
    (tower : DeformationHeckeIso.PatchedDeformationHeckeTower
      O (MvPowerSeries (Fin g) O) R_inf T_inf M_inf)
    (spec : DeformationHeckeIso.BaseSpecializationTower O R_inf R_S T_S M_inf M_S)
    (hreg : RingTheory.Sequence.IsRegular M_inf
      (MvPowerSeries.C ϖ :: List.ofFn (MvPowerSeries.X : Fin r → MvPowerSeries (Fin r) O))) :
    g = r ∧ Module.Free (MvPowerSeries (Fin r) O) M_inf ∧
      Module.FaithfullyFlat (MvPowerSeries (Fin r) O) M_inf ∧
      Module.Free O
        (M_inf ⧸ (PowerSeriesAugmentation.augIdeal O r •
          (⊤ : Submodule (MvPowerSeries (Fin r) O) M_inf))) ∧
      Nonempty ((MvPowerSeries (Fin g) O ≃ₐ[O] R_inf) × (R_inf ≃ₐ[O] T_inf)) ∧
      Nonempty (R_S ≃ₐ[O] T_S) := by
  have hgr_eq : g = r := hg_def.trans
    (GreenbergWilesDuality.balanced_minimal_coincidence sys L Q hSel hDualSel hCard hH hL hKill).1
  have hfinS : Module.Finite (MvPowerSeries (Fin r) O) M_inf :=
    Module.Finite.trans (R := MvPowerSeries (Fin r) O) T_inf M_inf
  rcases diamond_envelope_free_and_flat_of_regular_sequence hϖ hreg with
    ⟨hfreeS, -, hfflatS, -, -, hfreeO, -⟩
  let tot := diamondEnvelopeToBaseAlgEquiv hϖ hϖ_ne tower spec (le_of_eq hgr_eq) hreg
  exact ⟨hgr_eq, hfreeS, hfflatS, hfreeO, ⟨(tot.1, tot.2.1)⟩, ⟨tot.2.2⟩⟩
end SelmerComplexVars
end MultiplicityAndSelmerCapstone
/-- **Chebotarev Level-$N$ Killing Tower to Inertia Envelope Identification**
(`\label{thm:pmf-balanced-selmer-envelope-bridge}`). -/
theorem chebotarev_tower_uniform_inertia_rank
    {k PrimeIdx DualSelmer O : Type*} [Field k]
    [AddCommGroup DualSelmer] [Module k DualSelmer] [FiniteDimensional k DualSelmer]
    [CommRing O] {p r : ℕ} (hp : p.Prime) (hnil : IsNilpotent (p : O))
    (hr : Module.finrank k DualSelmer = r)
    (cand : ChebotarevPrimeSieving.LevelCandidateSpace k PrimeIdx DualSelmer p) :
    ∃ Q_seq : ℕ → Finset PrimeIdx, ∀ N : ℕ,
      (∀ q ∈ Q_seq N, q ∈ (cand.atLevel N).admissible ∧ p ^ N ∣ (cand.normNat q - 1)) ∧
      (Q_seq N).card = r ∧
      Function.Bijective (ChebotarevPrimeSieving.jointEval (cand.atLevel N).evalAt (Q_seq N)) ∧
      Nonempty ((MvPowerSeries (Fin r) O ⧸ PowerSeriesAugmentation.inertiaLevelIdeal O r p N) ≃ₐ[O]
        PowerSeriesAugmentation.InertiaGroupAlgebra O (Q_seq N).card p N) := by
  rcases ChebotarevPrimeSieving.exists_level_congruence_killing_sequence cand with ⟨Q_seq, hseq⟩
  refine ⟨Q_seq, fun N ↦ ?_⟩
  rcases hseq N with ⟨hadm, hcard, hbij, -⟩
  have hcard_r : (Q_seq N).card = r := hcard.trans hr
  refine ⟨hadm, hcard_r, hbij, ?_⟩
  rw [hcard_r]
  exact ⟨PowerSeriesAugmentation.quotientInertiaLevelIdealAlgEquiv O r p N hp hnil⟩
/-- **Pairwise-Disjoint Taylor–Wiles Prime Tower to Inertia Envelope Identification**
(`\label{thm:pmf-balanced-selmer-envelope-bridge}`). -/
theorem taylor_wiles_disjoint_tower_inertia_envelope
    {k PrimeIdx DualSelmer O : Type*} [Field k]
    [AddCommGroup DualSelmer] [Module k DualSelmer] [FiniteDimensional k DualSelmer]
    [CommRing O] {p r : ℕ} (hp : p.Prime) (hnil : IsNilpotent (p : O))
    (hr : Module.finrank k DualSelmer = r)
    (T : AuxiliaryPrimeSystem.TaylorWilesLevelSpace k PrimeIdx DualSelmer p) :
    ∃ Q_seq : ℕ → Finset PrimeIdx,
      Pairwise (fun m n ↦ Disjoint (Q_seq m) (Q_seq n)) ∧
      ∀ ⦃N : ℕ⦄, 1 ≤ N →
        (Q_seq N).card = r ∧
        (∀ q ∈ Q_seq N, p ^ N ∣ (T.levelCand.normNat q - 1) ∧
          Module.finrank k
            (TraceZeroAdjoint.frobeniusFixedSubspace (T.frobAt N q).unit) = 1) ∧
        Nonempty
          ((MvPowerSeries (Fin r) O ⧸ PowerSeriesAugmentation.inertiaLevelIdeal O r p N) ≃ₐ[O]
            PowerSeriesAugmentation.InertiaGroupAlgebra O (Q_seq N).card p N) := by
  classical
  rcases AuxiliaryPrimeSystem.exists_taylor_wiles_patching_prime_tower T with
    ⟨Q_seq, hDisj, hSeq⟩
  refine ⟨Q_seq, hDisj, fun {N} hN ↦ ?_⟩
  rcases hSeq hN with ⟨hcard, hq_props, -⟩
  have hcard_r : (Q_seq N).card = r := hcard.trans hr
  refine ⟨hcard_r, fun q hq ↦ ⟨(hq_props q hq).1, (hq_props q hq).2.2⟩, ?_⟩
  rw [hcard_r]
  exact ⟨PowerSeriesAugmentation.quotientInertiaLevelIdealAlgEquiv O r p N hp hnil⟩
end BaseLevelModularitySynthesis

/-! ### 4. Concrete Multi-Variable Witnesses and Four-Pillar Sharpness Counterexamples -/
section ConcreteWitnessesAndSharpness
local instance instFactThreePrime : Fact (Nat.Prime 3) := ⟨by decide⟩
local instance instFactFivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
/-- Nilpotency of `(p : ZMod (p ^ (k + 1)))` (`\label{prop:pmf-inertia-tower-witnesses}`). -/
theorem isNilpotent_prime_in_zmod_pow_succ (p k : ℕ) :
    IsNilpotent ((p : ℕ) : ZMod (p ^ (k + 1))) :=
  ⟨k + 1, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
/-- Producer 1 for `InertiaPatchingTower`: `3`-adic `r = 1` cyclic inertia tower over
`O_k = ZMod (3 ^ (k + 1))` (`\label{prop:pmf-inertia-tower-witnesses}`). -/
noncomputable def zmodThreeInertiaTower :
    InertiaPatchingTower
      (fun k ↦ ZMod (3 ^ (k + 1)))
      (fun k ↦ PowerSeriesAugmentation.InertiaGroupAlgebra (ZMod (3 ^ (k + 1))) 1 3 k) 1 3 where
  nilpotent_prime k := isNilpotent_prime_in_zmod_pow_succ 3 k
  coeffTrans k := UltrafilterLimitRing.zmodPowCastHom 3 (k + 1)
  trans k := (inertiaGroupAlgebraTrans
    (UltrafilterLimitRing.zmodPowCastHom 3 (k + 1)) 1 3 (Nat.le_add_right k 1)).toAddMonoidHom
  quotAction n k :=
    let eqv := (PowerSeriesAugmentation.quotientInertiaLevelIdealAlgEquiv
      (ZMod (3 ^ (k + 1))) 1 3 k Fact.out (isNilpotent_prime_in_zmod_pow_succ 3 k)).toRingHom
    if k ≤ n then (Module.toAddMonoidEnd _ _).comp eqv
    else (Module.toAddMonoidEnd (ZMod (3 ^ (k + 1))) _).comp
      ((AddMonoidAlgebra.lift (ZMod (3 ^ (k + 1))) (ZMod (3 ^ (k + 1)))
        (PowerSeriesAugmentation.InertiaGroup 1 3 k) 1).toRingHom.comp eqv)
  comm_of_le k n hkn q x := by
    have hk0 : k ≤ n := Nat.le_of_succ_le hkn
    simp only [hkn, hk0, ↓reduceIte, RingHom.comp_apply]
    let eqvCur := PowerSeriesAugmentation.quotientInertiaLevelIdealAlgEquiv
      (ZMod (3 ^ (k + 1))) 1 3 k Fact.out (isNilpotent_prime_in_zmod_pow_succ 3 k)
    let eqvSucc := PowerSeriesAugmentation.quotientInertiaLevelIdealAlgEquiv
      (ZMod (3 ^ ((k + 1) + 1))) 1 3 (k + 1) Fact.out (isNilpotent_prime_in_zmod_pow_succ 3 (k + 1))
    let tr := inertiaGroupAlgebraTrans (UltrafilterLimitRing.zmodPowCastHom 3 (k + 1)) 1 3
      (Nat.le_add_right k 1)
    change tr (eqvSucc q * x) = eqvCur (eqvCur.symm (tr (eqvSucc q))) * tr x
    rw [map_mul, eqvCur.apply_symm_apply]
/-- Producer 2 (`5`-adic `r = 2`, rank 2) for `InertiaPatchingTower`
(`\label{prop:pmf-inertia-tower-witnesses}`). -/
noncomputable def zmodFiveRankTwoInertiaTower :
    InertiaPatchingTower (fun k ↦ ZMod (5 ^ (k + 1)))
      (fun k ↦ Fin 2 → PowerSeriesAugmentation.InertiaGroupAlgebra (ZMod (5 ^ (k + 1))) 2 5 k)
      2 5 where
  nilpotent_prime k := isNilpotent_prime_in_zmod_pow_succ 5 k
  coeffTrans k := UltrafilterLimitRing.zmodPowCastHom 5 (k + 1)
  trans k :=
    { toFun := fun v i ↦ inertiaGroupAlgebraTrans
        (UltrafilterLimitRing.zmodPowCastHom 5 (k + 1)) 2 5 (Nat.le_add_right k 1) (v i)
      map_zero' := funext fun _ ↦ map_zero _
      map_add' := fun u v ↦ funext fun i ↦ map_add _ (u i) (v i) }
  quotAction _ k := (Module.toAddMonoidEnd _ _).comp
    (PowerSeriesAugmentation.quotientInertiaLevelIdealAlgEquiv
      (ZMod (5 ^ (k + 1))) 2 5 k Fact.out (isNilpotent_prime_in_zmod_pow_succ 5 k)).toRingHom
  comm_of_le k _ _ q x := by
    let eqvCur := PowerSeriesAugmentation.quotientInertiaLevelIdealAlgEquiv
      (ZMod (5 ^ (k + 1))) 2 5 k Fact.out (isNilpotent_prime_in_zmod_pow_succ 5 k)
    let eqvSucc := PowerSeriesAugmentation.quotientInertiaLevelIdealAlgEquiv
      (ZMod (5 ^ ((k + 1) + 1))) 2 5 (k + 1) Fact.out (isNilpotent_prime_in_zmod_pow_succ 5 (k + 1))
    let tr := inertiaGroupAlgebraTrans (UltrafilterLimitRing.zmodPowCastHom 5 (k + 1)) 2 5
      (Nat.le_add_right k 1)
    funext j
    change tr (eqvSucc q * x j) = eqvCur (eqvCur.symm (tr (eqvSucc q))) * tr (x j)
    rw [map_mul, eqvCur.apply_symm_apply]
/-- Mittag-Leffler surjectivity and patched rank-2 freeness for `zmodThreeInertiaTower` and
`zmodFiveRankTwoInertiaTower` (`\label{prop:pmf-inertia-tower-witnesses}`). -/
theorem zmodThree_and_zmodFive_inertiaTower_witness (k : ℕ) :
    Function.Surjective (@UltrafilterLimitRing.PatchedInverseLimit.projAddMonoidHom
      (fun m ↦ PowerSeriesAugmentation.InertiaGroupAlgebra (ZMod (3 ^ (m + 1))) 1 3 m) _
      zmodThreeInertiaTower.trans k) ∧
    Function.Surjective (@UltrafilterLimitRing.PatchedInverseLimit.projAddMonoidHom
      (fun m ↦ Fin 2 → PowerSeriesAugmentation.InertiaGroupAlgebra (ZMod (5 ^ (m + 1))) 2 5 m) _
      zmodFiveRankTwoInertiaTower.trans k) ∧
    @Module.Free (PowerSeriesAugmentation.InertiaGroupAlgebra (ZMod (5 ^ (k + 1))) 2 5 k)
      (Fin 2 → PowerSeriesAugmentation.InertiaGroupAlgebra (ZMod (5 ^ (k + 1))) 2 5 k)
      _ _ (zmodFiveRankTwoInertiaTower.patchedInertiaModule k) := by
  have hsurj3 := (inertiaPatchingTower_proj_surjective zmodThreeInertiaTower
    (fun m ↦ UltrafilterLimitRing.zmodPowCastHom_surjective 3 (m + 1))
    (fun m ↦ inertiaGroupAlgebraTrans_surjective
      (UltrafilterLimitRing.zmodPowCastHom_surjective 3 (m + 1)) 1 3 (Nat.le_add_right m 1)) k).2.2
  have hsurj5 := (inertiaPatchingTower_proj_surjective zmodFiveRankTwoInertiaTower
    (fun m ↦ UltrafilterLimitRing.zmodPowCastHom_surjective 5 (m + 1))
    (fun m w ↦ by
      have hs := inertiaGroupAlgebraTrans_surjective
        (UltrafilterLimitRing.zmodPowCastHom_surjective 5 (m + 1)) 2 5 (Nat.le_add_right m 1)
      exact ⟨fun j ↦ Classical.choose (hs (w j)),
        funext fun j ↦ Classical.choose_spec (hs (w j))⟩) k).2.2
  refine ⟨hsurj3, hsurj5, inertiaPatchingTower_patchedFree_of_level_bijective
    zmodFiveRankTwoInertiaTower k 2 (fun _ ↦ id) (fun _ _ _ ↦ rfl) (fun _ s u ↦ ?_)
    (N₀ := 0) (fun _ _ ↦ Function.bijective_id)⟩
  let eqvCur := PowerSeriesAugmentation.quotientInertiaLevelIdealAlgEquiv
    (ZMod (5 ^ (k + 1))) 2 5 k Fact.out (isNilpotent_prime_in_zmod_pow_succ 5 k)
  funext j
  change s * u j = eqvCur (eqvCur.symm s) * u j
  rw [eqvCur.apply_symm_apply]
/-- DVR multiplicity-2 `PatchedDeformationHeckeTower` at `r = 2` over `PowerSeries ℚ`
(`\label{prop:pmf-dvr-multivariable-witnesses}`). -/
noncomputable def dvrRatRankTwoMultiplicityTwoTower :
    DeformationHeckeIso.PatchedDeformationHeckeTower (PowerSeries ℚ)
      (MvPowerSeries (Fin 2) (PowerSeries ℚ)) (MvPowerSeries (Fin 2) (PowerSeries ℚ))
      (MvPowerSeries (Fin 2) (PowerSeries ℚ)) (Fin 2 → MvPowerSeries (Fin 2) (PowerSeries ℚ)) :=
  ⟨AlgHom.id _ _, Function.surjective_id, AlgHom.id _ _, Function.surjective_id,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
/-- DVR multiplicity-2 `BaseSpecializationTower` at `r = 2` over `PowerSeries ℚ`
(`\label{prop:pmf-dvr-multivariable-witnesses}`). -/
noncomputable def dvrRatRankTwoMultiplicityTwoSpecialization :
    DeformationHeckeIso.BaseSpecializationTower (PowerSeries ℚ)
      (MvPowerSeries (Fin 2) (PowerSeries ℚ)) (PowerSeries ℚ) (PowerSeries ℚ)
      (Fin 2 → MvPowerSeries (Fin 2) (PowerSeries ℚ)) (Fin 2 → PowerSeries ℚ) :=
  mvPowerSeriesPiSpecialization (PowerSeries ℚ) 2 2
/-- End-to-end verification of `r = 1` (`dim = 2`, `O = PowerSeries (ZMod 5)`) and `r = 2`
multiplicity-2 (`dim = 3`, `O = PowerSeries ℚ`) DVR patching and base descent
(`\label{prop:pmf-dvr-multivariable-witnesses}`). -/
theorem dvr_mod5_rankOne_and_rat_rankTwo_end_to_end_witness :
    let O₂ := PowerSeries ℚ
    let S₂ := MvPowerSeries (Fin 2) O₂
    let M₂ := Fin 2 → S₂
    ringKrullDim (MvPowerSeries (Fin 1) (PowerSeries (ZMod 5))) = (2 : WithBot ℕ∞) ∧
      ringKrullDim S₂ = (3 : WithBot ℕ∞) ∧ Module.FaithfullyFlat S₂ M₂ ∧
      Module.Free O₂ (M₂ ⧸ (PowerSeriesAugmentation.augIdeal O₂ 2 • (⊤ : Submodule S₂ M₂))) ∧
      Module.finrank O₂
        (M₂ ⧸ (PowerSeriesAugmentation.augIdeal O₂ 2 • (⊤ : Submodule S₂ M₂))) = 2 ∧
      Nonempty ((S₂ ≃ₐ[O₂] S₂) × (O₂ ≃ₐ[O₂] O₂)) := by
  dsimp only
  have hmax₁ : Ideal.span {(PowerSeries.X : PowerSeries (ZMod 5))} =
      IsLocalRing.maximalIdeal (PowerSeries (ZMod 5)) := PowerSeries.maximalIdeal_eq_span_X.symm
  have hmax₂ : Ideal.span {(PowerSeries.X : PowerSeries ℚ)} =
      IsLocalRing.maximalIdeal (PowerSeries ℚ) := PowerSeries.maximalIdeal_eq_span_X.symm
  have hdim₁ := (isDomain_and_ringKrullDim_mvPowerSeries_of_local_domain 1 hmax₁
    (PowerSeries.X_ne_zero (R := ZMod 5))).2
  have hdim₂ := (isDomain_and_ringKrullDim_mvPowerSeries_of_local_domain 2 hmax₂
    (PowerSeries.X_ne_zero (R := ℚ))).2
  have hmaxSeq₂ := isMaximalRegularSequence_mvPowerSeries_local 2 hmax₂
    (AuslanderBuchsbaumFree.isSMulRegular_powerSeries_X ℚ)
  have hntM₂ : Nontrivial (Fin 2 → MvPowerSeries (Fin 2) (PowerSeries ℚ)) :=
    ⟨⟨fun _ ↦ 1, 0, fun h ↦ one_ne_zero (congrFun h 0)⟩⟩
  have hregM₂ := AuslanderBuchsbaumFree.isRegular_of_free_of_isRegular_ring
    (Fin 2 → MvPowerSeries (Fin 2) (PowerSeries ℚ)) hmaxSeq₂.toIsRegular
  rcases diamond_envelope_free_and_flat_of_regular_sequence hmax₂ hregM₂ with
    ⟨-, -, hfflat₂, -, -, hfreeO₂, hrankO₂⟩
  have hrankM₂ : Module.finrank (MvPowerSeries (Fin 2) (PowerSeries ℚ))
      (Fin 2 → MvPowerSeries (Fin 2) (PowerSeries ℚ)) = 2 := by simp
  let tot := diamondEnvelopeToBaseAlgEquiv hmax₂ (PowerSeries.X_ne_zero (R := ℚ))
    dvrRatRankTwoMultiplicityTwoTower dvrRatRankTwoMultiplicityTwoSpecialization (le_refl 2) hregM₂
  exact ⟨hdim₁, hdim₂, hfflat₂, hfreeO₂, hrankO₂.trans hrankM₂, ⟨(tot.2.1, tot.2.2)⟩⟩
/-- Concrete witness connecting `lagrangianPoitouTateComplex` over `ZMod 5` at rank `r = 2` to
`taylor_wiles_balanced_envelope_dimension_match` over `O = PowerSeries (ZMod 5)`
(`\label{prop:pmf-dvr-multivariable-witnesses}`). -/
theorem lagrangian_mod5_to_dvr_modularity_witness :
    let sys := GreenbergWilesDuality.lagrangianPoitouTateComplex (ZMod 5) 3
    let L := GreenbergWilesDuality.activeCartanCond (ZMod 5) 3 ({0, 1} : Finset (Fin 3))
    let Q : Finset (Fin 3) := {0, 1}
    let g := Module.finrank (ZMod 5)
      (GreenbergWilesDuality.selmerSubspace sys (GreenbergWilesDuality.relaxAtFinset L Q))
    g = 2 ∧ g = Q.card ∧ IsDomain (MvPowerSeries (Fin g) (PowerSeries (ZMod 5))) ∧
      ringKrullDim (MvPowerSeries (Fin g) (PowerSeries (ZMod 5))) = (3 : WithBot ℕ∞) ∧
      Nonempty (PowerSeries (ZMod 5) ≃ₐ[PowerSeries (ZMod 5)] PowerSeries (ZMod 5)) := by
  dsimp only
  let sys := GreenbergWilesDuality.lagrangianPoitouTateComplex (ZMod 5) 3
  let L := GreenbergWilesDuality.activeCartanCond (ZMod 5) 3 ({0, 1} : Finset (Fin 3))
  let Q : Finset (Fin 3) := {0, 1}
  have hSel : Module.finrank (ZMod 5) (GreenbergWilesDuality.selmerSubspace sys L) = 2 := by
    rw [GreenbergWilesDuality.finrank_selmerSubspace_lagrangian_base]
    decide
  have hDual : Module.finrank (ZMod 5) (GreenbergWilesDuality.dualSelmerSubspace sys L) = 2 := by
    rw [GreenbergWilesDuality.finrank_dualSelmerSubspace_lagrangian_base]
    decide
  have hKill : GreenbergWilesDuality.dualSelmerSubspace sys
      (GreenbergWilesDuality.relaxAtFinset L Q) = ⊥ := by
    apply Submodule.finrank_eq_zero.mp
    rw [GreenbergWilesDuality.finrank_dualSelmerSubspace_lagrangian_relax]
    decide
  rcases taylor_wiles_balanced_envelope_dimension_match sys L Q hSel hDual (by decide)
      (fun q _ ↦ (GreenbergWilesDuality.isCartanLocalCond_activeCartanCond (ZMod 5) 3 {0, 1} q).1)
      (fun q _ ↦ (GreenbergWilesDuality.isCartanLocalCond_activeCartanCond (ZMod 5) 3 {0, 1} q).2)
      hKill PowerSeries.maximalIdeal_eq_span_X.symm (PowerSeries.X_ne_zero (R := ZMod 5)) with
    ⟨hg, hgQ, hdom, hdim, -⟩
  exact ⟨hg, hgQ, hdom, hdim, ⟨AlgEquiv.refl⟩⟩
/-- **Sharpness Synthesis I (Ultrafilter Selection, Artinian Truncation, and Adic Completion)**
(`\label{thm:pmf-sharpness-ultrafilter-and-completion}`). -/
theorem sharpness_ultrafilter_and_completion :
    (¬ ∃ a : ZMod 3,
      {n : ℕ | UltrafilterLimitRing.alternatingZModThree n = a} ∈ Filter.cofinite) ∧
    (UltrafilterLimitRing.ultrafilterLimit (Filter.hyperfilter ℕ)
        UltrafilterLimitRing.alternatingZModThree = 1 ∨
      UltrafilterLimitRing.ultrafilterLimit (Filter.hyperfilter ℕ)
        UltrafilterLimitRing.alternatingZModThree = 2) ∧
    (∀ a : ℤ, {n : ℕ | (n : ℤ) = a} ∉ Filter.hyperfilter ℕ) ∧
    ((Polynomial.X : Polynomial ℤ) ∉ Ring.jacobson (Polynomial ℤ)) ∧
    ((MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℤ) ∈ Ring.jacobson (MvPowerSeries (Fin 1) ℤ)) ∧
    (Module.Free (ℤ ⧸ Ideal.span {(2 : ℤ)}) (QuotSMulTop (2 : ℤ) (ZMod 3)) ∧
      ¬ Module.Free ℤ (ZMod 3)) := by
  rcases AuslanderBuchsbaumFree.non_jacobson_regular_element_fails_nakayama_ascent with
    ⟨-, -, -, hfreeQ, -, hnotFreeZ⟩
  exact ⟨UltrafilterLimitRing.cofinite_alternatingZModThree_fails_limit,
    UltrafilterLimitRing.hyperfilter_alternatingZModThree_limit_dichotomy,
    UltrafilterLimitRing.infinite_carrier_no_hyperfilter_point_limit,
    PowerSeriesAugmentation.polynomial_X_not_mem_jacobson,
    PowerSeriesAugmentation.X_mem_jacobson ℤ 0, ⟨hfreeQ, hnotFreeZ⟩⟩
/-- **Sharpness Synthesis IIa (Failure of Multivariable Freeness without Maximal Depth)**
(`\label{thm:pmf-sharpness-depth-and-tangent-excess}`). -/
theorem mvPowerSeries_augmentation_quotient_not_free :
    let S := MvPowerSeries (Fin 2) (ZMod 5)
    let rs := List.ofFn (MvPowerSeries.X : Fin 2 → S)
    let M := S ⧸ PowerSeriesAugmentation.augIdeal (ZMod 5) 2
    ringKrullDim S = (2 : WithBot ℕ∞) ∧
      Module.Free (S ⧸ Ideal.ofList rs) (M ⧸ (Ideal.ofList rs • (⊤ : Submodule S M))) ∧
      Module.supportDim S M = (0 : WithBot ℕ∞) ∧ ¬ RingTheory.Sequence.IsRegular M rs ∧
      ¬ Module.Flat S M ∧ ¬ Module.Free S M := by
  dsimp only
  let S := MvPowerSeries (Fin 2) (ZMod 5)
  let rs := List.ofFn (MvPowerSeries.X : Fin 2 → S)
  let 𝔞 := PowerSeriesAugmentation.augIdeal (ZMod 5) 2
  let M := S ⧸ 𝔞
  have hsupM : Module.supportDim S M = (0 : WithBot ℕ∞) := by
    rw [Module.supportDim_quotient_eq_ringKrullDim,
      ringKrullDim_eq_of_ringEquiv
        (PowerSeriesAugmentation.quotientAugIdealAlgEquiv (ZMod 5) 2).toRingEquiv,
      ringKrullDim_eq_zero_of_field (ZMod 5)]
  have hX0_ann : (MvPowerSeries.X 0 : S) ∈ Module.annihilator S M :=
    Module.mem_annihilator.mpr fun m ↦ by
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective m
      exact Ideal.Quotient.eq_zero_iff_mem.mpr
        (Ideal.mul_mem_right s 𝔞 (PowerSeriesAugmentation.X_mem_augIdeal (ZMod 5) 0))
  have hntM : Nontrivial M :=
    Function.Injective.nontrivial
      (PowerSeriesAugmentation.quotientAugIdealAlgEquiv (ZMod 5) 2).symm.injective
  have hnot_smul0 : ¬ IsSMulRegular M (MvPowerSeries.X 0 : S) := fun hreg0 ↦
    one_ne_zero (hreg0 (by
      change (MvPowerSeries.X 0 : S) • (1 : M) = (MvPowerSeries.X 0 : S) • (0 : M)
      rw [smul_zero, Module.mem_annihilator.mp hX0_ann (1 : M)]))
  have hnot_reg : ¬ RingTheory.Sequence.IsRegular M rs := fun hreg ↦ by
    have hrs_cons : rs = (MvPowerSeries.X 0 : S) :: [(MvPowerSeries.X 1 : S)] :=
      List.ofFn_succ (f := (MvPowerSeries.X : Fin 2 → S))
    rw [hrs_cons, RingTheory.Sequence.isRegular_cons_iff] at hreg
    exact hnot_smul0 hreg.1
  have hnot_free : ¬ Module.Free S M := fun hfree ↦ by
    have hfaith : FaithfulSMul S M := DeformationHeckeIso.faithfulSMul_of_free_of_nontrivial
    have hX0_zero : (MvPowerSeries.X 0 : S) = 0 :=
      hfaith.eq_of_smul_eq_smul fun m ↦ by rw [Module.mem_annihilator.mp hX0_ann m, zero_smul]
    exact one_ne_zero (PowerSeriesAugmentation.isSMulRegular_X (ZMod 5) (0 : Fin 2) (by
      change (MvPowerSeries.X 0 : S) * 1 = (MvPowerSeries.X 0 : S) * 0
      rw [hX0_zero, zero_mul, zero_mul]))
  exact ⟨ringKrullDim_mvPowerSeries_of_field (ZMod 5) 2,
    AuslanderBuchsbaumFree.free_quotient_of_ofList_eq_maximalIdeal M
      (maximalIdeal_mvPowerSeries_field_eq_ofList_X (ZMod 5) 2),
    hsupM, hnot_reg, fun hflat ↦ hnot_free Module.free_of_flat_of_isLocalRing, hnot_free⟩
/-- Deformed two-variable power-series ring `MvPowerSeries (Fin 2) (ZMod 5) ⧸ (X_1 ^ 2)` carrying a
nonzero nilpotent tangent excess (`\label{thm:pmf-sharpness-depth-and-tangent-excess}`). -/
abbrev MvPowerSeriesExcessDeformRing : Type :=
  MvPowerSeries (Fin 2) (ZMod 5) ⧸
    Ideal.span {(MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) (ZMod 5)) ^ 2}
/-- Surjective `ZMod 5`-algebra modularity map from `MvPowerSeriesExcessDeformRing` onto
`MvPowerSeries (Fin 1) (ZMod 5)` (`\label{thm:pmf-sharpness-depth-and-tangent-excess}`). -/
noncomputable def mvPowerSeriesExcessModAlgHom :
    MvPowerSeriesExcessDeformRing →ₐ[ZMod 5] MvPowerSeries (Fin 1) (ZMod 5) :=
  Ideal.Quotient.liftₐ
    (Ideal.span {(MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) (ZMod 5)) ^ 2})
    (PowerSeriesAugmentation.killLastVar (ZMod 5) 1)
    fun _ ha ↦ by
      have hle : Ideal.span {(MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) (ZMod 5)) ^ 2} ≤
          RingHom.ker (PowerSeriesAugmentation.killLastVar (ZMod 5) 1) := by
        rw [PowerSeriesAugmentation.ker_killLastVar, Ideal.span_singleton_le_iff_mem,
          Ideal.mem_span_singleton]
        exact ⟨MvPowerSeries.X (1 : Fin 2), sq _⟩
      exact hle ha
/-- Scalar `MvPowerSeries (Fin 2) (ZMod 5)`-module structure on `MvPowerSeries (Fin 1) (ZMod 5)`
induced by `killLastVar` (`\label{thm:pmf-sharpness-depth-and-tangent-excess}`). -/
noncomputable local instance instModuleMvPowerSeriesTwoOne :
    Module (MvPowerSeries (Fin 2) (ZMod 5)) (MvPowerSeries (Fin 1) (ZMod 5)) :=
  Module.compHom (MvPowerSeries (Fin 1) (ZMod 5))
    (PowerSeriesAugmentation.killLastVar (ZMod 5) 1).toRingHom
/-- Scalar `MvPowerSeriesExcessDeformRing`-module structure on `MvPowerSeries (Fin 1) (ZMod 5)`
induced by `mvPowerSeriesExcessModAlgHom`
(`\label{thm:pmf-sharpness-depth-and-tangent-excess}`). -/
noncomputable local instance instModuleMvPowerSeriesExcess :
    Module MvPowerSeriesExcessDeformRing (MvPowerSeries (Fin 1) (ZMod 5)) :=
  Module.compHom (MvPowerSeries (Fin 1) (ZMod 5)) mvPowerSeriesExcessModAlgHom.toRingHom
/-- Valid `PatchedDeformationHeckeTower` on formal power series with excess tangent dimension
`g = 2 > 1 = r` (`\label{thm:pmf-sharpness-depth-and-tangent-excess}`). -/
noncomputable def mvPowerSeriesExcessTower :
    DeformationHeckeIso.PatchedDeformationHeckeTower (ZMod 5)
      (MvPowerSeries (Fin 2) (ZMod 5)) MvPowerSeriesExcessDeformRing
      (MvPowerSeries (Fin 1) (ZMod 5)) (MvPowerSeries (Fin 1) (ZMod 5)) where
  pres := Ideal.Quotient.mkₐ (ZMod 5)
    (Ideal.span {(MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) (ZMod 5)) ^ 2})
  pres_surjective := Ideal.Quotient.mk_surjective
  modMap := mvPowerSeriesExcessModAlgHom
  modMap_surjective g := by
    obtain ⟨f, hf⟩ := PowerSeriesAugmentation.killLastVar_surjective (ZMod 5) 1 g
    exact ⟨Ideal.Quotient.mk _ f, hf⟩
  pres_smul _ _ := rfl
  modMap_smul _ _ := rfl
/-- **Sharpness Synthesis IIb (Failure of $R_\infty \simeq T_\infty$ under Tangent Excess $g > r$)**
(`\label{thm:pmf-sharpness-depth-and-tangent-excess}`). -/
theorem mvPowerSeries_tangent_excess_fails_isomorphism :
    let A := MvPowerSeries (Fin 2) (ZMod 5)
    let T := MvPowerSeries (Fin 1) (ZMod 5)
    (Module.finrank (ZMod 5)
      (GreenbergWilesDuality.selmerSubspace
        (GreenbergWilesDuality.lagrangianPoitouTateComplex (ZMod 5) 2)
        (GreenbergWilesDuality.relaxAtFinset
          (GreenbergWilesDuality.activeCartanCond (ZMod 5) 2 ({0} : Finset (Fin 2)))
          ({1} : Finset (Fin 2)))) = 2) ∧
      ringKrullDim A = (2 : WithBot ℕ∞) ∧ Module.supportDim A T = (1 : WithBot ℕ∞) ∧
      RingHom.ker mvPowerSeriesExcessTower.modMap.toRingHom ≠ ⊥ ∧
      ¬ Function.Injective mvPowerSeriesExcessTower.modMap ∧
      ¬ IsReduced MvPowerSeriesExcessDeformRing := by
  dsimp only
  have hInflate : Module.finrank (ZMod 5)
      (GreenbergWilesDuality.selmerSubspace
        (GreenbergWilesDuality.lagrangianPoitouTateComplex (ZMod 5) 2)
        (GreenbergWilesDuality.relaxAtFinset
          (GreenbergWilesDuality.activeCartanCond (ZMod 5) 2 ({0} : Finset (Fin 2)))
          ({1} : Finset (Fin 2)))) = 2 := by
    rw [GreenbergWilesDuality.finrank_selmerSubspace_lagrangian_relax]
    decide
  have hsupT : Module.supportDim (MvPowerSeries (Fin 2) (ZMod 5))
      (MvPowerSeries (Fin 1) (ZMod 5)) = (1 : WithBot ℕ∞) := by
    rw [mvPowerSeriesExcessTower.supportDim_A_eq_T, Module.supportDim_self_eq_ringKrullDim,
      ringKrullDim_mvPowerSeries_of_field (ZMod 5) 1]
    rfl
  let xLast : MvPowerSeries (Fin 2) (ZMod 5) := MvPowerSeries.X (1 : Fin 2)
  let yBar : MvPowerSeriesExcessDeformRing := Ideal.Quotient.mk (Ideal.span {xLast ^ 2}) xLast
  have hy_ne : yBar ≠ 0 := fun hy0 ↦ by
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hy0)
    have hx_mem : xLast ∈ PowerSeriesAugmentation.augIdeal (ZMod 5) 2 :=
      PowerSeriesAugmentation.X_mem_augIdeal (ZMod 5) (1 : Fin 2)
    have hmem2 : xLast ^ 2 * q ∈ PowerSeriesAugmentation.augIdeal (ZMod 5) 2 ^ 2 :=
      Ideal.mul_mem_right q _ (Ideal.pow_mem_pow hx_mem 2)
    have hdeg : (Finsupp.single (1 : Fin 2) 1).degree < 2 := by
      rw [Finsupp.degree_single]
      decide
    have hcoeff0 := PowerSeriesAugmentation.mem_pow_augIdeal_iff.mp hmem2
      (Finsupp.single (1 : Fin 2) 1) hdeg
    have hcoeff1 : MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1) xLast = 1 := by
      change MvPowerSeries.coeff (Finsupp.single (1 : Fin 2) 1)
        (MvPowerSeries.X (1 : Fin 2)) = 1
      rw [MvPowerSeries.coeff_X, ite_eq_left rfl]
    rw [hq, hcoeff0] at hcoeff1
    exact zero_ne_one hcoeff1
  have hy_ker : yBar ∈ RingHom.ker mvPowerSeriesExcessTower.modMap.toRingHom :=
    PowerSeriesAugmentation.killLastVar_X_last (ZMod 5) 1
  have hker_ne : RingHom.ker mvPowerSeriesExcessTower.modMap.toRingHom ≠ ⊥ := fun hbot ↦
    hy_ne (Ideal.mem_bot.mp (hbot ▸ hy_ker))
  have hy_sq : yBar ^ 2 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  exact ⟨hInflate, ringKrullDim_mvPowerSeries_of_field (ZMod 5) 2, hsupT, hker_ne,
    fun hinj ↦ hker_ne ((RingHom.injective_iff_ker_eq_bot _).mp hinj),
    fun _ ↦ hy_ne (IsNilpotent.eq_zero ⟨2, hy_sq⟩)⟩
end ConcreteWitnessesAndSharpness
end NumberTheory.GaloisRepresentations.PatchedModuleFlatness
end
