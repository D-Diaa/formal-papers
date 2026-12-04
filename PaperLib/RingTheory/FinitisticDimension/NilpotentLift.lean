module

public import PaperLib.RingTheory.FinitisticDimension.FlatGluing
public import Mathlib.CategoryTheory.Monoidal.Tor
public import TauCeti.Algebra.Category.ModuleCat.Monoidal.Tor
public import TauCeti.RingTheory.QuotSMulTop

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
import Mathlib.Algebra.Homology.Augment
import Mathlib.Algebra.Homology.HomologySequence
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Flat.CategoryTheory
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.Tactic.NoncommRing
import TauCeti.RingTheory.Flat.TensorProduct
import TauCeti.RingTheory.Ideal.TensorProduct

/-!
# Nilpotent-Ideal Lifting Criteria and `Tor` Vanishing for Finite Flat Dimension

This module establishes two general lifting criteria across a nilpotent ideal (Stacks Project
Tag 051C and Tag 05CG) together with degreewise `Tor` vanishing and dimension-shifting helpers
for modules of finite flat dimension.

## Main declarations

* `Module.eq_bot_of_isNilpotent_smul_eq`: nilpotent Nakayama lemma — if `I : Ideal R` is nilpotent
  and `I • K = K` for a submodule `K`, then `K = ⊥`.
* `Module.flat_of_flat_quotient_of_isNilpotent`: Stacks Project Tag 051C — if `I : Ideal R` is
  nilpotent, `M ⧸ I • ⊤` is flat over `R ⧸ I`, and `I.subtype.rTensor M` is injective, then `M`
  is flat over `R`.
* `Module.projective_of_flat_of_projective_quotient_of_isNilpotent`: Stacks Project Tag 05CG — if
  `I : Ideal R` is nilpotent, `M` is flat over `R`, and `M ⧸ I • ⊤` is projective over `R ⧸ I`,
  then `M` is projective over `R`.
* `Ideal.mapQSMulTop_injective_of_rTensor_injective`: if `0 → K → F → M → 0` is a short exact
  sequence of `R`-modules and `I.subtype.rTensor M` is injective, then `I.mapQSMulTop f` is
  injective.
* `ModuleCat.isZero_Tor_of_hasFlatDimensionLE`,
  `ModuleCat.isZero_Tor_X₁_of_shortExact_of_flat_X₂`,
  `ModuleCat.rTensor_injective_of_shortExact_of_isZero_Tor_one`,
  `ModuleCat.isZero_Tor_of_isZero_Tor_prod`: `Tor` vanishing above the flat dimension and short
  exact sequence / product vanishing lemmas in the first variable.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory LinearMap Submodule TensorProduct

/-! ### Lifting flatness and projectivity across nilpotent ideals (Tags 051C & 05CG) -/

section NilpotentLifting

variable {R : Type u} [CommRing R]

/-- **Nilpotent Nakayama lemma**: if `I : Ideal R` is nilpotent and `I • K = K` for a submodule
`K` of an `R`-module `M`, then `K = ⊥`. -/
theorem Module.eq_bot_of_isNilpotent_smul_eq {I : Ideal R} (hI : IsNilpotent I)
    {M : Type*} [AddCommGroup M] [Module R M] {K : Submodule R M} (hK : I • K = K) :
    K = ⊥ := by
  obtain ⟨n, hn⟩ := hI
  have hpow : ∀ k : ℕ, I ^ k • K = K := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, hK, ih]
  have hbot := hpow n
  rw [hn, zero_smul] at hbot
  exact hbot.symm

/-- **Stacks Project Tag 051C**: let `I : Ideal R` be a nilpotent ideal and `M` an `R`-module.
If `M ⧸ I • ⊤` is flat over `R ⧸ I` and `I ⊗[R] M → R ⊗[R] M` is injective, then `M` is flat over
`R`. -/
theorem Module.flat_of_flat_quotient_of_isNilpotent {I : Ideal R} (hI : IsNilpotent I)
    {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Flat (R ⧸ I) (M ⧸ I • (⊤ : Submodule R M))]
    (hIinj : Function.Injective (I.subtype.rTensor M)) :
    Module.Flat R M := by
  obtain ⟨n, hn⟩ := hI
  rw [Module.Flat.iff_rTensor_injective']
  intro J
  rw [injective_iff_map_eq_zero]
  intro t ht
  obtain ⟨u, rfl⟩ := I.mem_range_rTensor_inclusion_inf_pow hIinj n ht
  have hsub : Subsingleton (↥(J ⊓ I ^ n)) := by
    refine ⟨fun a b ↦ Subtype.ext ?_⟩
    let av : R := a.1
    let bv : R := b.1
    have ha : av ∈ (⊥ : Ideal R) := by
      have ha' : av ∈ I ^ n := a.2.2
      rwa [hn] at ha'
    have hb : bv ∈ (⊥ : Ideal R) := by
      have hb' : bv ∈ I ^ n := b.2.2
      rwa [hn] at hb'
    change av = bv
    rw [Ideal.mem_bot.mp ha, Ideal.mem_bot.mp hb]
  have hu : ∀ z : ↥(J ⊓ I ^ n) ⊗[R] M, z = 0 := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a m =>
      have ha : a = 0 := Subsingleton.elim a 0
      rw [ha, zero_tmul]
    | add x y hx hy => rw [hx, hy, add_zero]
  rw [hu u, map_zero]

/-- Elementary polynomial idempotent lifting in an arbitrary (possibly noncommutative) ring:
if `e ^ 2 - e` is nilpotent, then there exists an idempotent `p` such that `p - e` is a right
multiple of `e ^ 2 - e`. -/
private theorem exists_idempotent_lift_ring {A : Type*} [Ring A] (e : A)
    (he : IsNilpotent (e ^ 2 - e)) :
    ∃ p : A, p * p = p ∧ ∃ c : A, p - e = (e ^ 2 - e) * c := by
  obtain ⟨k, hk⟩ := he
  suffices h : ∀ (m : ℕ) (x : A), (x ^ 2 - x) ^ m = 0 →
      ∃ p : A, p * p = p ∧ ∃ c : A, p - x = (x ^ 2 - x) * c from h k e hk
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro x hx
    by_cases hm : m ≤ 1
    · interval_cases m
      · have h10 : (1 : A) = 0 := by simpa using hx
        refine ⟨0, by simp, 0, ?_⟩
        calc (0 : A) - x = -(1 * x) := by simp
          _ = -(0 * x) := by rw [h10]
          _ = (x ^ 2 - x) * 0 := by simp
      · have hx2 : x ^ 2 - x = 0 := by simpa using hx
        refine ⟨x, ?_, 0, by simp⟩
        rw [← sq]
        exact sub_eq_zero.mp hx2
    · let d : A := x ^ 2 - x
      let y : A := 3 * x ^ 2 - 2 * x ^ 3
      let g : A := 4 * x ^ 2 - 4 * x - 3
      have hcomm_dx : Commute d x := by
        dsimp [d, Commute, SemiconjBy]
        rw [sub_mul, mul_sub, sq, mul_assoc]
      have hcomm_dg : Commute d g := by
        dsimp [d, g, Commute, SemiconjBy]
        noncomm_ring
      have hy_sub : y - x = d * (1 - 2 * x) := by
        dsimp [d, y]
        noncomm_ring
      have hy2 : y ^ 2 - y = d ^ 2 * g := by
        dsimp [d, y, g]
        noncomm_ring
      have hpow : (y ^ 2 - y) ^ ((m + 1) / 2) = 0 := by
        rw [hy2, (hcomm_dg.pow_left 2).mul_pow, ← pow_mul]
        have hle : m ≤ 2 * ((m + 1) / 2) := by omega
        obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
        rw [hr, pow_add, hx, zero_mul, zero_mul]
      obtain ⟨p, hp, c₁, hc₁⟩ := ih ((m + 1) / 2) (by omega) y hpow
      refine ⟨p, hp, (1 - 2 * x) + d * g * c₁, ?_⟩
      calc p - x = (p - y) + (y - x) := by abel
        _ = (y ^ 2 - y) * c₁ + d * (1 - 2 * x) := by rw [hc₁, hy_sub]
        _ = d * (d * g * c₁) + d * (1 - 2 * x) := by
          rw [hy2, sq, mul_assoc (d * d) g c₁, mul_assoc d d (g * c₁), ← mul_assoc d g c₁]
        _ = d * ((1 - 2 * x) + d * g * c₁) := by rw [mul_add, add_comm]

/-- **Stacks Project Tag 05CG**: let `I : Ideal R` be a nilpotent ideal and `M` a flat `R`-module.
If `M ⧸ I • ⊤` is projective over `R ⧸ I`, then `M` is projective over `R`. -/
theorem Module.projective_of_flat_of_projective_quotient_of_isNilpotent {I : Ideal R}
    (hI : IsNilpotent I) {M : Type v} [AddCommGroup M] [Module R M]
    [Module.Flat R M] [Module.Projective (R ⧸ I) (M ⧸ I • (⊤ : Submodule R M))] :
    Module.Projective R M := by
  let F := M →₀ R
  let π : F →ₗ[R] M := Finsupp.linearCombination R _root_.id
  have hπ : Function.Surjective π := Finsupp.linearCombination_surjective R Function.surjective_id
  let πBar : (F ⧸ I • (⊤ : Submodule R F)) →ₗ[R ⧸ I] (M ⧸ I • (⊤ : Submodule R M)) :=
    (I.mapQSMulTop π).extendScalarsOfSurjective Ideal.Quotient.mk_surjective
  have hπBar : Function.Surjective πBar := I.mapQSMulTop_surjective hπ
  obtain ⟨σBar, hσBar⟩ := Module.projective_lifting_property πBar LinearMap.id hπBar
  let qF : F →ₗ[R] (F ⧸ I • (⊤ : Submodule R F)) := (I • (⊤ : Submodule R F)).mkQ
  let eBarR : F →ₗ[R] (F ⧸ I • (⊤ : Submodule R F)) :=
    (σBar.comp πBar).restrictScalars R ∘ₗ qF
  obtain ⟨e₀, he₀⟩ := Module.projective_lifting_property qF eBarR (Submodule.mkQ_surjective _)
  have hd_range : ∀ x : F, (e₀ ^ 2 - e₀) x ∈ I • (⊤ : Submodule R F) := fun x ↦ by
    rw [← Submodule.Quotient.mk_eq_zero]
    change qF (e₀ (e₀ x) - e₀ x) = 0
    rw [map_sub]
    have hq1 : ∀ y : F, qF (e₀ y) = σBar (πBar (qF y)) := fun y ↦
      LinearMap.congr_fun he₀ y
    rw [hq1 (e₀ x), hq1 x]
    have hidem : πBar (σBar (πBar (qF x))) = πBar (qF x) :=
      LinearMap.congr_fun hσBar (πBar (qF x))
    rw [hidem, sub_self]
  obtain ⟨n, hn⟩ := hI
  have hI' : IsNilpotent I := ⟨n, hn⟩
  have hd_pow : ∀ k : ℕ, ∀ x : F, ((e₀ ^ 2 - e₀) ^ k) x ∈ I ^ k • (⊤ : Submodule R F) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have hmul : ((e₀ ^ 2 - e₀) ^ (k + 1)) x = (e₀ ^ 2 - e₀) (((e₀ ^ 2 - e₀) ^ k) x) := by
        rw [pow_succ']
        rfl
      rw [hmul, pow_succ, mul_smul]
      have hmem := ih x
      refine Submodule.smul_induction_on hmem
        (fun a ha z _ ↦ ?_) (fun u v hu hv ↦ by rw [map_add]; exact Submodule.add_mem _ hu hv)
      rw [map_smul]
      exact Submodule.smul_mem_smul ha (hd_range z)
  have hd_nil : IsNilpotent (e₀ ^ 2 - e₀) := by
    refine ⟨n, ?_⟩
    apply LinearMap.ext
    intro x
    have hmem := hd_pow n x
    rw [hn, zero_smul] at hmem
    exact (Submodule.mem_bot R).mp hmem
  obtain ⟨e, he_idem, c, hc⟩ := exists_idempotent_lift_ring e₀ hd_nil
  have he_qF : ∀ x : F, qF (e x) = σBar (πBar (qF x)) := fun x ↦ by
    have hdiff : e x - e₀ x ∈ I • (⊤ : Submodule R F) := by
      have h1 : e x - e₀ x = (e₀ ^ 2 - e₀) (c x) :=
        congrArg (fun f : Module.End R F ↦ f x) hc
      rw [h1]
      exact hd_range (c x)
    have hqeq : qF (e x) = qF (e₀ x) := by
      rw [← sub_eq_zero, ← map_sub]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hdiff
    rw [hqeq]
    exact LinearMap.congr_fun he₀ x
  let P := LinearMap.range e
  let rP : F →ₗ[R] P := e.codRestrict P fun x ↦ LinearMap.mem_range_self e x
  have hrP_comp : rP.comp P.subtype = LinearMap.id := by
    apply LinearMap.ext
    rintro ⟨_, ⟨x, rfl⟩⟩
    apply Subtype.ext
    exact congrArg (fun f : Module.End R F ↦ f x) he_idem
  have hPproj : Module.Projective R P := Module.Projective.of_split P.subtype rP hrP_comp
  let g : P →ₗ[R] M := π.comp P.subtype
  let qM : M →ₗ[R] (M ⧸ I • (⊤ : Submodule R M)) := (I • (⊤ : Submodule R M)).mkQ
  have hπBar_qF : ∀ y : F, πBar (qF y) = qM (π y) := fun y ↦ by
    change I.mapQSMulTop π (Submodule.Quotient.mk y) = Submodule.Quotient.mk (π y)
    exact I.mapQSMulTop_mk π y
  have hg_surj : Function.Surjective g := by
    have htop : LinearMap.range g ⊔ I • (⊤ : Submodule R M) = ⊤ := by
      rw [eq_top_iff]
      intro m _
      obtain ⟨x, rfl⟩ := hπ m
      have hq : qM (π (e x)) = qM (π x) := by
        rw [← hπBar_qF (e x), ← hπBar_qF x, he_qF x]
        exact LinearMap.congr_fun hσBar (πBar (qF x))
      have hdiff : π x - π (e x) ∈ I • (⊤ : Submodule R M) := by
        rw [← Submodule.Quotient.mk_eq_zero]
        change qM (π x - π (e x)) = 0
        rw [map_sub]
        exact sub_eq_zero.mpr hq.symm
      have hsum : π x = g ⟨e x, LinearMap.mem_range_self e x⟩ + (π x - π (e x)) := by
        change π x = π (e x) + (π x - π (e x))
        abel
      rw [hsum]
      exact Submodule.add_mem_sup (LinearMap.mem_range_self g _) hdiff
    let Q := M ⧸ LinearMap.range g
    have hIQ : I • (⊤ : Submodule R Q) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ y
      have hm : m ∈ LinearMap.range g ⊔ I • (⊤ : Submodule R M) := by
        rw [htop]; exact Submodule.mem_top
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hm
      have ha0 : (LinearMap.range g).mkQ a = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ha
      rw [map_add, ha0, zero_add]
      have hmap : Submodule.map (LinearMap.range g).mkQ (I • (⊤ : Submodule R M)) ≤
          I • (⊤ : Submodule R Q) := by
        rw [Submodule.map_smul'']
        exact Submodule.smul_mono le_rfl le_top
      exact hmap ⟨b, hb, rfl⟩
    have hQbot : (⊤ : Submodule R Q) = ⊥ := Module.eq_bot_of_isNilpotent_smul_eq hI' hIQ
    intro m
    have hm0 : (LinearMap.range g).mkQ m = 0 := by
      have : (LinearMap.range g).mkQ m ∈ (⊥ : Submodule R Q) := by
        rw [← hQbot]; exact Submodule.mem_top
      exact (Submodule.mem_bot R).mp this
    exact (Submodule.Quotient.mk_eq_zero _).mp hm0
  have hg_inj : Function.Injective g := by
    let K := LinearMap.ker g
    have hK_mapQ_inj : Function.Injective (I.mapQSMulTop K.subtype) := by
      have hlT : Function.Injective (K.subtype.lTensor (R ⧸ I)) :=
        LinearMap.lTensor_injective_of_exact_of_flat g hg_surj K.subtype
          (Submodule.injective_subtype K) (LinearMap.exact_subtype_ker_map g) (R ⧸ I)
      have hcomm : (I.mapQSMulTop K.subtype).restrictScalars R ∘ₗ
            (TensorProduct.quotTensorEquivQuotSMul K I).toLinearMap =
          (TensorProduct.quotTensorEquivQuotSMul P I).toLinearMap ∘ₗ
            K.subtype.lTensor (R ⧸ I) := by
        refine TensorProduct.ext' fun q k ↦ ?_
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
        simp [Ideal.mapQSMulTop_mk]
      have hcomp_inj : Function.Injective
          ((I.mapQSMulTop K.subtype).restrictScalars R ∘ₗ
            (TensorProduct.quotTensorEquivQuotSMul K I).toLinearMap) := by
        rw [hcomm]
        exact (TensorProduct.quotTensorEquivQuotSMul P I).injective.comp hlT
      exact Function.Injective.of_comp_right hcomp_inj
        (TensorProduct.quotTensorEquivQuotSMul K I).surjective
    have hgBar_inj : Function.Injective (I.mapQSMulTop g) := by
      rw [injective_iff_map_eq_zero]
      intro y hy
      obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.mkQ_surjective _ y
      obtain ⟨z, rfl⟩ := hx
      have hqz : πBar (qF (e z)) = 0 := by
        rw [hπBar_qF (e z)]
        change Submodule.Quotient.mk (g ⟨e z, LinearMap.mem_range_self e z⟩) = 0
        rw [← I.mapQSMulTop_mk g ⟨e z, LinearMap.mem_range_self e z⟩]
        exact hy
      have hσ0 : qF (e z) = 0 := by
        have h2 : qF (e (e z)) = σBar (πBar (qF (e z))) := he_qF (e z)
        have h3 : e (e z) = e z := congrArg (fun f : Module.End R F ↦ f z) he_idem
        rw [← h3, h2, hqz, map_zero]
      have hmemF : e z ∈ I • (⊤ : Submodule R F) := (Submodule.Quotient.mk_eq_zero _).mp hσ0
      have hmemP : (⟨e z, LinearMap.mem_range_self e z⟩ : P) ∈ I • (⊤ : Submodule R P) := by
        have hmap : Submodule.map rP (I • (⊤ : Submodule R F)) ≤ I • (⊤ : Submodule R P) := by
          rw [Submodule.map_smul'']
          exact Submodule.smul_mono le_rfl le_top
        have hval : rP (e z) = ⟨e z, LinearMap.mem_range_self e z⟩ := by
          apply Subtype.ext
          exact congrArg (fun f : Module.End R F ↦ f z) he_idem
        exact hval ▸ hmap ⟨e z, hmemF, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr hmemP
    have hIK : I • (⊤ : Submodule R K) = ⊤ := by
      rw [eq_top_iff]
      intro k _
      have h0 : I.mapQSMulTop K.subtype (Submodule.Quotient.mk k) = 0 := by
        apply hgBar_inj
        rw [map_zero, ← LinearMap.comp_apply, ← Ideal.mapQSMulTop_comp]
        have hcomp0 : g.comp K.subtype = 0 := by ext a; exact a.2
        rw [hcomp0]
        simp [Ideal.mapQSMulTop_mk]
      have hk0 : (Submodule.Quotient.mk k : K ⧸ I • (⊤ : Submodule R K)) = 0 :=
        hK_mapQ_inj (h0.trans (map_zero _).symm)
      exact (Submodule.Quotient.mk_eq_zero _).mp hk0
    have hKbot : (⊤ : Submodule R K) = ⊥ := Module.eq_bot_of_isNilpotent_smul_eq hI' hIK
    rw [injective_iff_map_eq_zero]
    intro p hp
    have hpK : (⟨p, hp⟩ : K) ∈ (⊥ : Submodule R K) := by
      rw [← hKbot]; exact Submodule.mem_top
    exact congrArg Subtype.val ((Submodule.mem_bot R).mp hpK)
  exact Module.Projective.of_equiv (LinearEquiv.ofBijective g ⟨hg_inj, hg_surj⟩)

/-- If `0 → K → F → M → 0` is a short exact sequence of `R`-modules and `I.subtype.rTensor M` is
injective, then `I.mapQSMulTop f : K ⧸ I • ⊤ → F ⧸ I • ⊤` is injective. -/
theorem Ideal.mapQSMulTop_injective_of_rTensor_injective {I : Ideal R}
    {K F M : Type*} [AddCommGroup K] [Module R K] [AddCommGroup F] [Module R F]
    [AddCommGroup M] [Module R M] {f : K →ₗ[R] F} {g : F →ₗ[R] M}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g)
    (hI : Function.Injective (I.subtype.rTensor M)) :
    Function.Injective (I.mapQSMulTop f) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨k, rfl⟩ := Submodule.mkQ_surjective _ y
  change I.mapQSMulTop f (Submodule.Quotient.mk k) = 0 at hy
  rw [I.mapQSMulTop_mk] at hy
  have hfk : f k ∈ I • (⊤ : Submodule R F) := (Submodule.Quotient.mk_eq_zero _).mp hy
  let μF : I ⊗[R] F →ₗ[R] F := (TensorProduct.lid R F).toLinearMap ∘ₗ I.subtype.rTensor F
  let μK : I ⊗[R] K →ₗ[R] K := (TensorProduct.lid R K).toLinearMap ∘ₗ I.subtype.rTensor K
  let μM : I ⊗[R] M →ₗ[R] M := (TensorProduct.lid R M).toLinearMap ∘ₗ I.subtype.rTensor M
  have hmem : f k ∈ LinearMap.range μF := by rwa [I.subtype_rTensor_range F]
  obtain ⟨t, ht⟩ := hmem
  have hcomm_g : μM.comp (g.lTensor I) = g.comp μF := by ext a x; simp [μM, μF]
  have hμM0 : μM (g.lTensor I t) = 0 := by
    rw [← LinearMap.comp_apply, hcomm_g, LinearMap.comp_apply, ht, hfg.apply_apply_eq_zero]
  have hgt0 : g.lTensor I t = 0 := by
    have hμM_inj : Function.Injective μM := (TensorProduct.lid R M).injective.comp hI
    exact hμM_inj (hμM0.trans (map_zero _).symm)
  obtain ⟨u, hu⟩ := (lTensor_exact I hfg hg t).mp hgt0
  have hcomm_f : μF.comp (f.lTensor I) = f.comp μK := by ext a x; simp [μF, μK]
  have hfk' : f (μK u) = f k := by
    rw [← LinearMap.comp_apply, ← hcomm_f, LinearMap.comp_apply, hu, ht]
  have hk_eq : k = μK u := (hf hfk').symm
  have hk_mem : k ∈ I • (⊤ : Submodule R K) := by
    rw [← I.subtype_rTensor_range K, hk_eq]
    exact LinearMap.mem_range_self μK u
  exact (Submodule.Quotient.mk_eq_zero _).mpr hk_mem

end NilpotentLifting

/-! ### `Tor` vanishing above the flat dimension and short exact sequence lemmas -/

section TorHelpers

open Limits

variable {A : Type u} [CommRing A]

/-- Prepend a projective cover `0 → K → F → M → 0` to a projective resolution `Q` of `K`,
producing a projective resolution of `M` whose degree `n + 1` object is `Q.complex.X n`. -/
private noncomputable def augmentProjectiveResolution {K F M : ModuleCat.{u} A} [Projective F]
    (i : K ⟶ F) (p : F ⟶ M) (hi : Function.Injective i.hom) (hp : Function.Surjective p.hom)
    (hip : Function.Exact i.hom p.hom) (Q : ProjectiveResolution K) :
    ProjectiveResolution M := by
  let q : Q.complex.X 0 ⟶ K :=
    Q.π.f 0 ≫ (HomologicalComplex.singleObjXSelf _ 0 _).hom
  have hq : Q.complex.d 1 0 ≫ q = 0 := by
    simp only [q, ← Category.assoc, Q.complex_d_comp_π_f_zero, Limits.zero_comp]
  let f := q ≫ i
  have hf : Q.complex.d 1 0 ≫ f = 0 := by
    dsimp only [f]
    rw [← Category.assoc, hq, Limits.zero_comp]
  let C := Q.complex.augment f hf
  let p' : C.X 0 ⟶ M := p
  have hp_zero : C.d 1 0 ≫ p' = 0 := by
    apply ModuleCat.hom_ext
    ext x
    exact hip.apply_apply_eq_zero (q.hom x)
  refine
    { complex := C
      projective := fun n ↦ by
        cases n with
        | zero => exact inferInstanceAs (Projective F)
        | succ n => exact Q.projective n
      π := (ChainComplex.toSingle₀Equiv C M).symm ⟨p', hp_zero⟩
      quasiIso := ⟨fun n ↦ ?_⟩ }
  cases n with
  | zero =>
    rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
    · dsimp
      simp only [ChainComplex.toSingle₀Equiv_symm_apply_f_zero]
      refine ⟨?_, (ModuleCat.epi_iff_surjective _).mpr hp⟩
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      obtain ⟨k, rfl⟩ := (hip x).mp hx
      obtain ⟨y, hy⟩ := (ModuleCat.epi_iff_surjective q).mp inferInstance k
      exact ⟨y, congrArg i.hom hy⟩
    all_goals rfl
  | succ n =>
    rw [quasiIsoAt_iff_exactAt' _ _ (ChainComplex.exactAt_succ_single_obj _ _),
      HomologicalComplex.exactAt_iff' C (n + 2) (n + 1) n (by simp) (by simp)]
    cases n with
    | zero =>
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      have hqx0 : q.hom x = 0 := hi (by
        have hx1 : i.hom (q.hom x) = 0 := hx
        simpa only [map_zero] using hx1)
      have hx' : Q.π.f 0 x = 0 := by
        apply (ModuleCat.mono_iff_injective
          (HomologicalComplex.singleObjXSelf _ 0 _).hom).mp inferInstance
        exact hqx0
      exact (ShortComplex.moduleCat_exact_iff _).mp Q.exact₀ x hx'
    | succ n => exact Q.exact_succ n

private theorem augmentProjectiveResolution_complex {K F M : ModuleCat.{u} A} [Projective F]
    (i : K ⟶ F) (p : F ⟶ M) (hi : Function.Injective i.hom) (hp : Function.Surjective p.hom)
    (hip : Function.Exact i.hom p.hom) (Q : ProjectiveResolution K) :
    (augmentProjectiveResolution i p hi hp hip Q).complex =
      Q.complex.augment
        ((Q.π.f 0 ≫ (HomologicalComplex.singleObjXSelf _ 0 _).hom) ≫ i)
        (by simp only [← Category.assoc, Q.complex_d_comp_π_f_zero, Limits.zero_comp]) :=
  rfl

/-- If `M : ModuleCat.{u} A` has `Module.HasFlatDimensionLE A M m`, then
`Tor_k^A(X, M) = 0` for every `X : ModuleCat.{u} A` and every `k > m`. -/
theorem ModuleCat.isZero_Tor_of_hasFlatDimensionLE (X : ModuleCat.{u} A) :
    ∀ {m : ℕ} (M : ModuleCat.{u} A), Module.HasFlatDimensionLE A M m →
      ∀ k : ℕ, m < k → IsZero (((Tor (ModuleCat.{u} A) k).obj X).obj M) := by
  intro m
  induction m with
  | zero =>
    intro M hM k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    clear hk
    revert M
    induction j with
    | zero =>
      intro M hM
      have : Module.Flat A M := Module.hasFlatDimensionLE_zero_iff.mp hM
      let F : ModuleCat.{u} A := ModuleCat.of A (M →₀ A)
      let p : F ⟶ M := ModuleCat.ofHom (Finsupp.linearCombination A _root_.id)
      have hp : Function.Surjective p.hom :=
        Finsupp.linearCombination_surjective A Function.surjective_id
      let K : ModuleCat.{u} A := ModuleCat.of A (LinearMap.ker p.hom)
      let i : K ⟶ F := ModuleCat.ofHom (LinearMap.ker p.hom).subtype
      have hi : Function.Injective i.hom := Submodule.injective_subtype _
      have hip : Function.Exact i.hom p.hom := LinearMap.exact_subtype_ker_map p.hom
      let Q := CategoryTheory.projectiveResolution K
      let R := augmentProjectiveResolution i p hi hp hip Q
      let q : Q.complex.X 0 ⟶ K :=
        Q.π.f 0 ≫ (HomologicalComplex.singleObjXSelf _ 0 _).hom
      have hzero : IsZero (((((tensoringLeft _).obj X).mapHomologicalComplex _).obj
          R.complex).homology 1) := by
        rw [← HomologicalComplex.exactAt_iff_isZero_homology,
          HomologicalComplex.exactAt_iff' _ 2 1 0 (by simp) (by simp),
          ShortComplex.moduleCat_exact_iff]
        rw [show R.complex = _ from augmentProjectiveResolution_complex i p hi hp hip Q]
        change ∀ y : X ⊗[A] (Q.complex.X 0),
          ((i.hom.comp q.hom).lTensor X) y = 0 →
          ∃ z : X ⊗[A] (Q.complex.X 1),
            ((Q.complex.d 1 0).hom.lTensor X) z = y
        intro y hy
        have hq_surj : Function.Surjective q.hom :=
          (ModuleCat.epi_iff_surjective q).mp inferInstance
        have hq_ex : Function.Exact (Q.complex.d 1 0).hom q.hom := fun z ↦ by
          have h1 := (ShortComplex.moduleCat_exact_iff _).mp Q.exact₀ z
          refine ⟨fun hz ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
          · have hz' : Q.π.f 0 z = 0 := by
              apply (ModuleCat.mono_iff_injective
                (HomologicalComplex.singleObjXSelf _ 0 _).hom).mp inferInstance
              exact hz
            exact h1 hz'
          · rw [← hw]
            have h0 : Q.complex.d 1 0 ≫ q = 0 := by
              simp only [q, ← Category.assoc, Q.complex_d_comp_π_f_zero, Limits.zero_comp]
            exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h0) w
        have hi_inj : Function.Injective (i.hom.lTensor X) :=
          LinearMap.lTensor_injective_of_exact_of_flat p.hom hp i.hom hi hip X
        have hqy : q.hom.lTensor X y = 0 := by
          apply hi_inj
          rw [map_zero, ← LinearMap.lTensor_comp_apply]
          exact hy
        exact (lTensor_exact X hq_ex hq_surj y).mp hqy
      exact hzero.of_iso (R.isoLeftDerivedObj ((tensoringLeft _).obj X) 1)
    | succ j ihj =>
      intro M hM
      let F : ModuleCat.{u} A := ModuleCat.of A (M →₀ A)
      let p : F ⟶ M := ModuleCat.ofHom (Finsupp.linearCombination A _root_.id)
      have hp : Function.Surjective p.hom :=
        Finsupp.linearCombination_surjective A Function.surjective_id
      have hFflat : Module.Flat A F := Module.Flat.of_projective
      let K : ModuleCat.{u} A := ModuleCat.of A (LinearMap.ker p.hom)
      have hK0 : Module.HasFlatDimensionLE A K 0 :=
        (Module.hasFlatDimensionLE_succ_iff_ker p.hom hp 0).mp
          (Module.hasFlatDimensionLE_of_le (Nat.zero_le 1) hM)
      let i : K ⟶ F := ModuleCat.ofHom (LinearMap.ker p.hom).subtype
      have hi : Function.Injective i.hom := Submodule.injective_subtype _
      have hip : Function.Exact i.hom p.hom := LinearMap.exact_subtype_ker_map p.hom
      let Q := CategoryTheory.projectiveResolution K
      let R := augmentProjectiveResolution i p hi hp hip Q
      have hTorK : IsZero (((Tor (ModuleCat.{u} A) (j + 1)).obj X).obj K) := ihj K hK0
      have hQ_ex : ((((tensoringLeft _).obj X).mapHomologicalComplex _).obj
          Q.complex).ExactAt (j + 1) :=
        (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
          (hTorK.of_iso (Q.isoLeftDerivedObj ((tensoringLeft _).obj X) (j + 1)).symm)
      have hR_ex : ((((tensoringLeft _).obj X).mapHomologicalComplex _).obj
          R.complex).ExactAt (j + 2) := by
        rw [HomologicalComplex.exactAt_iff' _ (j + 3) (j + 2) (j + 1) (by simp) (by simp),
          ShortComplex.moduleCat_exact_iff]
        rw [HomologicalComplex.exactAt_iff' _ (j + 2) (j + 1) j (by simp) (by simp),
          ShortComplex.moduleCat_exact_iff] at hQ_ex
        exact hQ_ex
      exact ((HomologicalComplex.exactAt_iff_isZero_homology _ _).mp hR_ex).of_iso
        (R.isoLeftDerivedObj ((tensoringLeft _).obj X) (j + 2))
  | succ m ih =>
    intro M hM k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    let F : ModuleCat.{u} A := ModuleCat.of A (M →₀ A)
    let p : F ⟶ M := ModuleCat.ofHom (Finsupp.linearCombination A _root_.id)
    have hp : Function.Surjective p.hom :=
      Finsupp.linearCombination_surjective A Function.surjective_id
    have hFflat : Module.Flat A F := Module.Flat.of_projective
    let K : ModuleCat.{u} A := ModuleCat.of A (LinearMap.ker p.hom)
    have hKm : Module.HasFlatDimensionLE A K m :=
      (Module.hasFlatDimensionLE_succ_iff_ker p.hom hp m).mp hM
    let i : K ⟶ F := ModuleCat.ofHom (LinearMap.ker p.hom).subtype
    have hi : Function.Injective i.hom := Submodule.injective_subtype _
    have hip : Function.Exact i.hom p.hom := LinearMap.exact_subtype_ker_map p.hom
    let Q := CategoryTheory.projectiveResolution K
    let R := augmentProjectiveResolution i p hi hp hip Q
    have hTorK : IsZero (((Tor (ModuleCat.{u} A) (j' + 1)).obj X).obj K) :=
      ih K hKm (j' + 1) (by omega)
    have hQ_ex : ((((tensoringLeft _).obj X).mapHomologicalComplex _).obj
        Q.complex).ExactAt (j' + 1) :=
      (HomologicalComplex.exactAt_iff_isZero_homology _ _).mpr
        (hTorK.of_iso (Q.isoLeftDerivedObj ((tensoringLeft _).obj X) (j' + 1)).symm)
    have hR_ex : ((((tensoringLeft _).obj X).mapHomologicalComplex _).obj
        R.complex).ExactAt (j' + 2) := by
      rw [HomologicalComplex.exactAt_iff' _ (j' + 3) (j' + 2) (j' + 1) (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff]
      rw [HomologicalComplex.exactAt_iff' _ (j' + 2) (j' + 1) j' (by simp) (by simp),
        ShortComplex.moduleCat_exact_iff] at hQ_ex
      exact hQ_ex
    exact ((HomologicalComplex.exactAt_iff_isZero_homology _ _).mp hR_ex).of_iso
      (R.isoLeftDerivedObj ((tensoringLeft _).obj X) (j' + 2))

/-- If `0 → X₁ → X₂ → X₃ → 0` is a short exact sequence of `A`-modules and `X₂` is flat, then
for every `M : ModuleCat.{u} A` and every `i ≥ 1`, `Tor_{i+1}(X₃, M) = 0 → Tor_i(X₁, M) = 0`. -/
theorem ModuleCat.isZero_Tor_X₁_of_shortExact_of_flat_X₂ {S : ShortComplex (ModuleCat.{u} A)}
    (hS : S.ShortExact) [Module.Flat A S.X₂] (M : ModuleCat.{u} A) {i : ℕ} (hi : 1 ≤ i)
    (h₃ : IsZero (((Tor (ModuleCat.{u} A) (i + 1)).obj S.X₃).obj M)) :
    IsZero (((Tor (ModuleCat.{u} A) i).obj S.X₁).obj M) := by
  let P := CategoryTheory.projectiveResolution M
  let F (X : ModuleCat.{u} A) : ChainComplex (ModuleCat.{u} A) ℕ :=
    (((tensoringLeft _).obj X).mapHomologicalComplex _).obj P.complex
  let T : ShortComplex (ChainComplex (ModuleCat.{u} A) ℕ) :=
    ShortComplex.mk
      ((NatTrans.mapHomologicalComplex ((tensoringLeft _).map S.f) _).app P.complex)
      ((NatTrans.mapHomologicalComplex ((tensoringLeft _).map S.g) _).app P.complex)
      (by ext n : 2; simp [← comp_whiskerRight])
  have hT : T.ShortExact := by
    refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
    have : Module.Flat A (P.complex.X n) := Module.Flat.of_projective
    refine .mk' (Module.Flat.rTensor_shortComplex_exact _ S hS.exact) ?_ ?_
    · rw [ModuleCat.mono_iff_injective]
      exact Module.Flat.rTensor_preserves_injective_linearMap _
        ((ModuleCat.mono_iff_injective _).1 hS.mono_f)
    · rw [ModuleCat.epi_iff_surjective]
      exact LinearMap.rTensor_surjective _ ((ModuleCat.epi_iff_surjective _).1 hS.epi_g)
  have hX₂_i : IsZero ((F S.X₂).homology i) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact (ModuleCat.isZero_Tor_succ_of_flat S.X₂ M j).of_iso
      (P.isoLeftDerivedObj ((tensoringLeft _).obj S.X₂) (j + 1)).symm
  have hX₃_succ : IsZero ((F S.X₃).homology (i + 1)) :=
    h₃.of_iso (P.isoLeftDerivedObj ((tensoringLeft _).obj S.X₃) (i + 1)).symm
  have hX₁_i : IsZero ((F S.X₁).homology i) :=
    (hT.homology_exact₁ (i + 1) i rfl).isZero_X₂ (hX₃_succ.eq_of_src _ _) (hX₂_i.eq_of_tgt _ _)
  exact hX₁_i.of_iso (P.isoLeftDerivedObj ((tensoringLeft _).obj S.X₁) i)

/-- If `0 → X₁ → X₂ → X₃ → 0` is a short exact sequence of `A`-modules and `Tor₁(X₃, M) = 0`, then
`S.f.hom.rTensor M : X₁ ⊗[A] M → X₂ ⊗[A] M` is injective. -/
theorem ModuleCat.rTensor_injective_of_shortExact_of_isZero_Tor_one
    {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact) (M : ModuleCat.{u} A)
    (h₃ : IsZero (((Tor (ModuleCat.{u} A) 1).obj S.X₃).obj M)) :
    Function.Injective (S.f.hom.rTensor M) := by
  let P := CategoryTheory.projectiveResolution M
  let F (X : ModuleCat.{u} A) : ChainComplex (ModuleCat.{u} A) ℕ :=
    (((tensoringLeft _).obj X).mapHomologicalComplex _).obj P.complex
  let T : ShortComplex (ChainComplex (ModuleCat.{u} A) ℕ) :=
    ShortComplex.mk
      ((NatTrans.mapHomologicalComplex ((tensoringLeft _).map S.f) _).app P.complex)
      ((NatTrans.mapHomologicalComplex ((tensoringLeft _).map S.g) _).app P.complex)
      (by ext n : 2; simp [← comp_whiskerRight])
  have hT : T.ShortExact := by
    refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
    have : Module.Flat A (P.complex.X n) := Module.Flat.of_projective
    refine .mk' (Module.Flat.rTensor_shortComplex_exact _ S hS.exact) ?_ ?_
    · rw [ModuleCat.mono_iff_injective]
      exact Module.Flat.rTensor_preserves_injective_linearMap _
        ((ModuleCat.mono_iff_injective _).1 hS.mono_f)
    · rw [ModuleCat.epi_iff_surjective]
      exact LinearMap.rTensor_surjective _ ((ModuleCat.epi_iff_surjective _).1 hS.epi_g)
  have hX₃_1 : IsZero ((F S.X₃).homology 1) :=
    h₃.of_iso (P.isoLeftDerivedObj ((tensoringLeft _).obj S.X₃) 1).symm
  have hmono0 : Mono (HomologicalComplex.homologyMap T.f 0) :=
    (hT.homology_exact₁ 1 0 rfl).mono_g_iff.mpr (hX₃_1.eq_of_src _ _)
  let e (X : ModuleCat.{u} A) : (F X).homology 0 ⟶ X ⊗ M :=
    (F X).homologyι 0 ≫ P.fromLeftDerivedZero' ((tensoringLeft _).obj X)
  have heIso (X : ModuleCat.{u} A) : IsIso (e X) := by
    change IsIso ((ChainComplex.isoHomologyι₀ (F X)).hom ≫
      (asIso (P.fromLeftDerivedZero' ((tensoringLeft _).obj X))).hom)
    infer_instance
  have hnat : HomologicalComplex.homologyMap T.f 0 ≫ e S.X₂ =
      e S.X₁ ≫ S.f ▷ M := by
    dsimp only [F, T, e]
    simp only [HomologicalComplex.homologyι_naturality_assoc, Category.assoc]
    congr 1
    rw [← cancel_epi (HomologicalComplex.pOpcycles _ 0)]
    simp only [HomologicalComplex.p_opcyclesMap_assoc,
      ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero',
      ProjectiveResolution.pOpcycles_comp_fromLeftDerivedZero'_assoc]
    exact (whisker_exchange S.f (P.π.f 0)).symm
  have hmono_r : Mono (S.f ▷ M) := by
    have := heIso S.X₁
    have := heIso S.X₂
    have hfac : inv (e S.X₁) ≫ HomologicalComplex.homologyMap T.f 0 ≫ e S.X₂ =
        S.f ▷ M := by
      rw [hnat, IsIso.inv_hom_id_assoc]
    have h1 : Mono (HomologicalComplex.homologyMap T.f 0 ≫ e S.X₂) := mono_comp _ _
    have h2 : Mono (inv (e S.X₁) ≫ HomologicalComplex.homologyMap T.f 0 ≫ e S.X₂) :=
      mono_comp _ _
    rwa [hfac] at h2
  simpa [ModuleCat.hom_whiskerRight] using (ModuleCat.mono_iff_injective (S.f ▷ M)).mp hmono_r

/-- If `Tor_n(X × Y, M) = 0`, then `Tor_n(X, M) = 0` and `Tor_n(Y, M) = 0`. -/
theorem ModuleCat.isZero_Tor_of_isZero_Tor_prod {X Y : ModuleCat.{u} A} (M : ModuleCat.{u} A)
    {n : ℕ} (h : IsZero (((Tor (ModuleCat.{u} A) n).obj (ModuleCat.of A (X × Y))).obj M)) :
    IsZero (((Tor (ModuleCat.{u} A) n).obj X).obj M) ∧
      IsZero (((Tor (ModuleCat.{u} A) n).obj Y).obj M) := by
  let iX : X ⟶ ModuleCat.of A (X × Y) := ModuleCat.ofHom (LinearMap.inl A X Y)
  let rX : ModuleCat.of A (X × Y) ⟶ X := ModuleCat.ofHom (LinearMap.fst A X Y)
  let iY : Y ⟶ ModuleCat.of A (X × Y) := ModuleCat.ofHom (LinearMap.inr A X Y)
  let rY : ModuleCat.of A (X × Y) ⟶ Y := ModuleCat.ofHom (LinearMap.snd A X Y)
  have hX : iX ≫ rX = 𝟙 X := by ext; simp [iX, rX]
  have hY : iY ≫ rY = 𝟙 Y := by ext; simp [iY, rY]
  let G : ModuleCat.{u} A ⥤ ModuleCat.{u} A :=
    (Functor.flip (Tor (ModuleCat.{u} A) n)).obj M
  constructor
  · have hsplit : G.map iX ≫ G.map rX = 𝟙 (G.obj X) := by
      rw [← G.map_comp, hX, G.map_id]
    rw [IsZero.iff_id_eq_zero]
    change 𝟙 (G.obj X) = 0
    rw [← hsplit, h.eq_of_tgt (G.map iX) 0, Limits.zero_comp]
  · have hsplit : G.map iY ≫ G.map rY = 𝟙 (G.obj Y) := by
      rw [← G.map_comp, hY, G.map_id]
    rw [IsZero.iff_id_eq_zero]
    change 𝟙 (G.obj Y) = 0
    rw [← hsplit, h.eq_of_tgt (G.map iY) 0, Limits.zero_comp]

end TorHelpers
