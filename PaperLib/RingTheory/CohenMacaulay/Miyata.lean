/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Length

import Mathlib.RingTheory.ZMod.LocalRing
import TauCeti.RingTheory.Length

/-!
# Splitting-Lifting Modulo Ideal Powers and Miyata's Theorem

Elementary, `Ext`-free splitting-lifting criterion over commutative Noetherian local rings
(`Module.exists_section_of_forall_split_mod_pow`) and **Miyata's theorem (1967)**
(`Module.exists_section_of_linearEquiv_prod`): a short exact sequence `0 → A → B → C → 0` of
finitely generated modules over a Noetherian local ring splits whenever `B ≃ₗ[R] A × C`.

## Main declarations

- `LinearMap.quotSMulTopMap`, `LinearEquiv.quotSMulTopMap`, `LinearEquiv.quotSMulTopProd`:
  induced maps modulo `I • ⊤`, right exactness (`LinearMap.ker_quotSMulTopMap_of_exact`), and
  injectivity criterion (`LinearMap.injective_quotSMulTopMap_iff`).
- `Module.exists_section_of_linearEquiv_prod_of_isFiniteLength`: Miyata's theorem for finite-length
  modules over any commutative ring.
- `Module.exists_section_of_forall_split_mod_pow`: unified splitting-lifting lemma via Artin–Rees
  and Krull's intersection theorem.
- `Module.exists_section_of_linearEquiv_prod`: **Miyata's theorem (1967)** over any commutative
  Noetherian local ring.
- `Module.zmod4_split_witness`, `Module.zmod4_not_split_witness`,
  `Module.zmod4_isEmpty_linearEquiv_prod`: positive and sharpness witnesses over `ZMod 4`.
-/

@[expose] public section

open IsLocalRing
open scoped Pointwise

universe u v₁ v₂ v₃

section QuotSMulTopMap

variable {R : Type u} [CommRing R]

namespace LinearMap

variable {M : Type v₁} [AddCommGroup M] [Module R M]
  {N : Type v₂} [AddCommGroup N] [Module R N]
  {P : Type v₃} [AddCommGroup P] [Module R P]

/-- The `R`-linear map `M ⧸ (I • ⊤) →ₗ[R] N ⧸ (I • ⊤)` induced by `f : M →ₗ[R] N`. -/
def quotSMulTopMap (I : Ideal R) (f : M →ₗ[R] N) :
    (M ⧸ (I • (⊤ : Submodule R M))) →ₗ[R] (N ⧸ (I • (⊤ : Submodule R N))) :=
  Submodule.mapQ (I • ⊤) (I • ⊤) f <| Submodule.map_le_iff_le_comap.mp <| by
    rw [Submodule.map_smul'', Submodule.map_top]; exact Submodule.smul_mono le_rfl le_top

/-- Definitional characterization of `LinearMap.quotSMulTopMap`. -/
theorem quotSMulTopMap_def (I : Ideal R) (f : M →ₗ[R] N) :
    f.quotSMulTopMap I = Submodule.mapQ (I • ⊤) (I • ⊤) f (Submodule.map_le_iff_le_comap.mp <| by
      rw [Submodule.map_smul'', Submodule.map_top]; exact Submodule.smul_mono le_rfl le_top) :=
  rfl

@[grind =]
theorem quotSMulTopMap_mkQ (I : Ideal R) (f : M →ₗ[R] N) (x : M) :
    f.quotSMulTopMap I ((I • (⊤ : Submodule R M)).mkQ x) = (I • (⊤ : Submodule R N)).mkQ (f x) :=
  rfl

@[simp]
theorem quotSMulTopMap_id (I : Ideal R) :
    (LinearMap.id (R := R) (M := M)).quotSMulTopMap I = LinearMap.id := by ext x; rfl

@[simp]
theorem quotSMulTopMap_comp (I : Ideal R) (g : N →ₗ[R] P) (f : M →ₗ[R] N) :
    (g.comp f).quotSMulTopMap I = (g.quotSMulTopMap I).comp (f.quotSMulTopMap I) := by ext x; rfl

/-- If `f` is surjective, then `f.quotSMulTopMap I` is surjective. -/
theorem quotSMulTopMap_surjective (I : Ideal R) {f : M →ₗ[R] N} (hf : Function.Surjective f) :
    Function.Surjective (f.quotSMulTopMap I) := fun y ↦ by
  obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective _ y; obtain ⟨m, rfl⟩ := hf n
  exact ⟨(I • (⊤ : Submodule R M)).mkQ m, rfl⟩

/-- Right exactness modulo `I`: for an exact pair `M -i→ N -p→ P` with `p` surjective, the
kernel of `p.quotSMulTopMap I` equals the range of `i.quotSMulTopMap I`. -/
theorem ker_quotSMulTopMap_of_exact (I : Ideal R) {i : M →ₗ[R] N} {p : N →ₗ[R] P}
    (hp : Function.Surjective p) (hex : Function.Exact i p) :
    LinearMap.ker (p.quotSMulTopMap I) = LinearMap.range (i.quotSMulTopMap I) := by
  have hmap : (I • (⊤ : Submodule R N)).map p = I • (⊤ : Submodule R P) := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hp]
  ext x; obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective _ x
  rw [LinearMap.mem_ker, quotSMulTopMap_mkQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    LinearMap.mem_range]
  constructor
  · intro hpn
    obtain ⟨n', hn', hp'⟩ := Submodule.mem_map.mp (hmap.symm ▸ hpn)
    obtain ⟨m, hm⟩ : n - n' ∈ LinearMap.range i := by
      rw [← LinearMap.exact_iff.mp hex, LinearMap.mem_ker, map_sub, hp', sub_self]
    refine ⟨(I • (⊤ : Submodule R M)).mkQ m, ?_⟩
    rw [quotSMulTopMap_mkQ, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq, hm]
    simpa [sub_eq_add_neg] using neg_mem hn'
  · rintro ⟨q, hq⟩; obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [quotSMulTopMap_mkQ, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hq
    have hpn : -p n ∈ I • (⊤ : Submodule R P) := by
      rw [← zero_sub, ← hex.apply_apply_eq_zero m, ← map_sub, ← hmap]
      exact Submodule.mem_map_of_mem hq
    simpa using neg_mem hpn

/-- For an injective `i : M →ₗ[R] N`, `i.quotSMulTopMap I` is injective iff
`range i ⊓ (I • ⊤) = map i (I • ⊤)`. -/
theorem injective_quotSMulTopMap_iff (I : Ideal R) {i : M →ₗ[R] N} (hi : Function.Injective i) :
    Function.Injective (i.quotSMulTopMap I) ↔
      LinearMap.range i ⊓ (I • (⊤ : Submodule R N)) =
        Submodule.map i (I • (⊤ : Submodule R M)) := by
  constructor
  · intro hinj
    refine le_antisymm ?_ (le_inf (fun _ ⟨m, _, hm⟩ ↦ ⟨m, hm⟩) (by
      rw [Submodule.map_smul'', Submodule.map_top]; exact Submodule.smul_mono le_rfl le_top))
    rintro _ ⟨⟨m, rfl⟩, hmem⟩
    have h0 : i.quotSMulTopMap I ((I • (⊤ : Submodule R M)).mkQ m) = 0 := by
      rw [quotSMulTopMap_mkQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact hmem
    exact Submodule.mem_map_of_mem
      ((Submodule.Quotient.mk_eq_zero _).mp (hinj (h0.trans (map_zero _).symm)))
  · intro heq; rw [injective_iff_map_eq_zero]; intro q hq
    obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ q
    rw [quotSMulTopMap_mkQ, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hq
    have hmem : i m ∈ Submodule.map i (I • (⊤ : Submodule R M)) := by
      rw [← heq]; exact ⟨⟨m, rfl⟩, hq⟩
    obtain ⟨m', hm', hmm⟩ := Submodule.mem_map.mp hmem
    exact (Submodule.Quotient.mk_eq_zero _).mpr (by rwa [← hi hmm])

end LinearMap

namespace LinearEquiv

/-- Canonical isomorphism `(M × N) ⧸ (I • ⊤) ≃ₗ[R] (M ⧸ (I • ⊤)) × (N ⧸ (I • ⊤))`. -/
def quotSMulTopProd (I : Ideal R) (M : Type v₁) [AddCommGroup M] [Module R M]
    (N : Type v₂) [AddCommGroup N] [Module R N] :
    ((M × N) ⧸ (I • (⊤ : Submodule R (M × N)))) ≃ₗ[R]
      (M ⧸ (I • (⊤ : Submodule R M))) × (N ⧸ (I • (⊤ : Submodule R N))) :=
  LinearEquiv.ofLinearMap
    (Submodule.liftQ _ (((I • (⊤ : Submodule R M)).mkQ.comp (LinearMap.fst R M N)).prod
      ((I • (⊤ : Submodule R N)).mkQ.comp (LinearMap.snd R M N))) <|
      Submodule.smul_le.mpr fun r hr _ _ ↦ by
        rw [LinearMap.mem_ker, LinearMap.prod_apply]
        exact Prod.ext
          ((Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul hr Submodule.mem_top))
          ((Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul hr Submodule.mem_top)))
    (((LinearMap.inl R M N).quotSMulTopMap I).coprod ((LinearMap.inr R M N).quotSMulTopMap I))
    (LinearMap.ext fun p ↦ by
      obtain ⟨x, y⟩ := p; obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective _ x
      obtain ⟨n, rfl⟩ := Submodule.mkQ_surjective _ y
      change ((I • (⊤ : Submodule R M)).mkQ m, (I • (⊤ : Submodule R N)).mkQ 0) +
          ((I • (⊤ : Submodule R M)).mkQ 0, (I • (⊤ : Submodule R N)).mkQ n) = _; simp)
    (LinearMap.ext fun q ↦ by
      obtain ⟨⟨m, n⟩, rfl⟩ := Submodule.mkQ_surjective _ q
      change (I • (⊤ : Submodule R (M × N))).mkQ (m, 0) +
          (I • (⊤ : Submodule R (M × N))).mkQ (0, n) = _
      rw [← map_add]; simp)

variable {M : Type v₁} [AddCommGroup M] [Module R M] {N : Type v₂} [AddCommGroup N] [Module R N]

/-- The induced equivalence `M ⧸ (I • ⊤) ≃ₗ[R] N ⧸ (I • ⊤)` from `e : M ≃ₗ[R] N`. -/
def quotSMulTopMap (I : Ideal R) (e : M ≃ₗ[R] N) :
    (M ⧸ (I • (⊤ : Submodule R M))) ≃ₗ[R] (N ⧸ (I • (⊤ : Submodule R N))) :=
  LinearEquiv.ofLinearMap (e.toLinearMap.quotSMulTopMap I) (e.symm.toLinearMap.quotSMulTopMap I)
    (by rw [← LinearMap.quotSMulTopMap_comp]; simp) (by rw [← LinearMap.quotSMulTopMap_comp]; simp)

theorem quotSMulTopMap_mkQ (I : Ideal R) (e : M ≃ₗ[R] N) (x : M) :
    e.quotSMulTopMap I ((I • (⊤ : Submodule R M)).mkQ x) = (I • (⊤ : Submodule R N)).mkQ (e x) :=
  rfl

theorem quotSMulTopProd_mkQ (I : Ideal R) (m : M) (n : N) :
    quotSMulTopProd I M N ((I • (⊤ : Submodule R (M × N))).mkQ (m, n)) =
      ((I • (⊤ : Submodule R M)).mkQ m, (I • (⊤ : Submodule R N)).mkQ n) :=
  rfl

end LinearEquiv

end QuotSMulTopMap

section FiniteLengthMiyata

variable {R : Type u} [CommRing R]

private lemma isFiniteLength_linearMap_of_finite {C : Type v₁} [AddCommGroup C] [Module R C]
    [Module.Finite R C] {M : Type v₂} [AddCommGroup M] [Module R M]
    (hM : IsFiniteLength R M) : IsFiniteLength R (C →ₗ[R] M) := by
  obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := C)
  let ev : (C →ₗ[R] M) →ₗ[R] (Fin k → M) :=
    { toFun := fun f j ↦ f (g j), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hev : Function.Injective ev := fun _ _ h ↦ LinearMap.ext_on_range hg (fun j ↦ congrFun h j)
  obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hM
  exact (isFiniteLength_iff_isNoetherian_isArtinian (R := R) (M := LinearMap.range ev)).mpr
    ⟨inferInstance, inferInstance⟩ |>.of_surjective
      (f := (LinearEquiv.ofInjective ev hev).symm.toLinearMap)
      (LinearEquiv.ofInjective ev hev).symm.surjective

private lemma length_prod_eq_add {M : Type v₁} [AddCommGroup M] [Module R M]
    {N : Type v₂} [AddCommGroup N] [Module R N] :
    Module.length R (M × N) = Module.length R M + Module.length R N :=
  Module.length_eq_add_of_exact (LinearMap.inl R M N) (LinearMap.snd R M N)
    LinearMap.inl_injective LinearMap.snd_surjective
    (LinearMap.exact_iff.mpr (by ext ⟨m, n⟩; simp [eq_comm]))

/-- **Miyata's theorem for finite-length modules.** Over any commutative ring `R`, if
`0 → A -i→ B -p→ C → 0` is a short exact sequence with `C` finitely generated and `B` of finite
length, and `B ≃ₗ[R] A × C`, then `p` admits an `R`-linear section. -/
theorem Module.exists_section_of_linearEquiv_prod_of_isFiniteLength
    {A : Type v₁} [AddCommGroup A] [Module R A] {B : Type v₂} [AddCommGroup B] [Module R B]
    {C : Type v₃} [AddCommGroup C] [Module R C] [Module.Finite R C]
    {i : A →ₗ[R] B} {p : B →ₗ[R] C}
    (hi : Function.Injective i) (hp : Function.Surjective p) (hex : Function.Exact i p)
    (hB : IsFiniteLength R B) (he : Nonempty (B ≃ₗ[R] A × C)) :
    ∃ s : C →ₗ[R] B, p.comp s = LinearMap.id := by
  obtain ⟨e⟩ := he
  have hAlen : IsFiniteLength R A := by
    obtain ⟨_, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp hB
    exact (isFiniteLength_iff_isNoetherian_isArtinian (R := R) (M := LinearMap.range i)).mpr
      ⟨inferInstance, inferInstance⟩ |>.of_surjective
        (f := (LinearEquiv.ofInjective i hi).symm.toLinearMap)
        (LinearEquiv.ofInjective i hi).symm.surjective
  let φ : (C →ₗ[R] A) →ₗ[R] (C →ₗ[R] B) := LinearMap.llcomp R C A B i
  let ψ : (C →ₗ[R] B) →ₗ[R] (C →ₗ[R] C) := LinearMap.llcomp R C B C p
  have hφ_inj : Function.Injective φ := fun _ _ hf ↦
    LinearMap.ext fun c ↦ hi (LinearMap.congr_fun hf c)
  have hex_hom : Function.Exact φ ψ := by
    rw [LinearMap.exact_iff]; ext g; simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hg
      have hmem : ∀ c : C, g c ∈ LinearMap.range i := fun c ↦ by
        rw [← LinearMap.exact_iff.mp hex, LinearMap.mem_ker]; exact LinearMap.congr_fun hg c
      choose f hf using hmem
      refine ⟨{ toFun := f
                map_add' := fun c₁ c₂ ↦ hi (by rw [map_add, hf, hf, hf, map_add])
                map_smul' := fun r c ↦ hi (by rw [map_smul, hf, hf, map_smul]; rfl) },
        LinearMap.ext hf⟩
    · rintro ⟨f, rfl⟩; exact LinearMap.ext fun c ↦ hex.apply_apply_eq_zero (f c)
  have hlen_ses : Module.length R (C →ₗ[R] B) =
      Module.length R (C →ₗ[R] A) + Module.length R (LinearMap.range ψ) :=
    Module.length_eq_add_of_exact φ ψ.rangeRestrict hφ_inj ψ.surjective_rangeRestrict
      (LinearMap.exact_iff.mpr <| by
        simpa [LinearMap.ker_rangeRestrict] using LinearMap.exact_iff.mp hex_hom)
  let eHom : (C →ₗ[R] B) ≃ₗ[R] (C →ₗ[R] A) × (C →ₗ[R] C) := LinearEquiv.ofLinearMap
    ((LinearMap.llcomp R C B A ((LinearMap.fst R A C).comp e.toLinearMap)).prod
      (LinearMap.llcomp R C B C ((LinearMap.snd R A C).comp e.toLinearMap)))
    ((LinearMap.llcomp R C A B (e.symm.toLinearMap.comp (LinearMap.inl R A C))).coprod
      (LinearMap.llcomp R C C B (e.symm.toLinearMap.comp (LinearMap.inr R A C))))
    (LinearMap.ext fun ⟨_, _⟩ ↦ Prod.ext (LinearMap.ext fun _ ↦ by simp)
      (LinearMap.ext fun _ ↦ by simp))
    (LinearMap.ext fun g ↦ LinearMap.ext fun c ↦ by
      change e.symm ((e (g c)).1, 0) + e.symm (0, (e (g c)).2) = g c; rw [← map_add]; simp)
  have hrange_len : Module.length R (LinearMap.range ψ) =
      Module.length R (⊤ : Submodule R (C →ₗ[R] C)) := by
    rw [Submodule.topEquiv.length_eq]
    exact WithTop.add_left_cancel
      (Module.length_ne_top_iff.mpr (isFiniteLength_linearMap_of_finite hAlen))
      (hlen_ses.symm.trans (eHom.length_eq.trans length_prod_eq_add))
  have htop : LinearMap.range ψ = ⊤ :=
    Submodule.eq_of_le_of_length_eq le_top (by
      rw [hrange_len, Submodule.topEquiv.length_eq]
      exact Module.length_ne_top_iff.mpr
        (isFiniteLength_linearMap_of_finite (hB.of_surjective (f := p) hp))) hrange_len
  exact (LinearMap.range_eq_top.mp htop) LinearMap.id

end FiniteLengthMiyata

section SplittingLifting

variable {R : Type u} [CommRing R]

private lemma map_smul_top_le_aux {M : Type v₁} [AddCommGroup M] [Module R M]
    {N : Type v₂} [AddCommGroup N] [Module R N] (I : Ideal R) (f : M →ₗ[R] N) :
    (I • (⊤ : Submodule R M)).map f ≤ I • (⊤ : Submodule R N) := by
  rw [Submodule.map_smul'', Submodule.map_top]; exact Submodule.smul_mono le_rfl le_top

private lemma mem_smul_pi_iff {I : Ideal R} {A : Type v₁} [AddCommGroup A] [Module R A]
    {r : ℕ} (v : Fin r → A) :
    v ∈ I • (⊤ : Submodule R (Fin r → A)) ↔ ∀ j : Fin r, v j ∈ I • (⊤ : Submodule R A) := by
  refine ⟨fun hv j ↦ map_smul_top_le_aux I
    (LinearMap.proj (R := R) (φ := fun _ : Fin r ↦ A) j) ⟨v, hv, rfl⟩, fun hv ↦ ?_⟩
  have hsum : v = ∑ j : Fin r, LinearMap.single R (fun _ : Fin r ↦ A) j (v j) := by
    ext j; simp [Finset.sum_apply, LinearMap.single_apply]
  rw [hsum]
  exact Submodule.sum_mem _ fun j _ ↦ map_smul_top_le_aux I
    (LinearMap.single R (fun _ : Fin r ↦ A) j) (Submodule.mem_map_of_mem (hv j))

private lemma exists_approx_of_section_mod
    {A : Type v₁} [AddCommGroup A] [Module R A] {B : Type v₂} [AddCommGroup B] [Module R B]
    {C : Type v₃} [AddCommGroup C] [Module R C] {J : Ideal R} {i : A →ₗ[R] B} {p : B →ₗ[R] C}
    (hi : Function.Injective i) (hp : Function.Surjective p) (hex : Function.Exact i p)
    (hinter : LinearMap.range i ⊓ (J • (⊤ : Submodule R B)) =
      Submodule.map i (J • (⊤ : Submodule R A)))
    {q : ℕ} {π : (Fin q → R) →ₗ[R] C} {h : (Fin q → R) →ₗ[R] B} (hph : p.comp h = π)
    {α : LinearMap.ker π →ₗ[R] A} (hiα : ∀ x : LinearMap.ker π, i (α x) = h x)
    (s : (C ⧸ (J • (⊤ : Submodule R C))) →ₗ[R] (B ⧸ (J • (⊤ : Submodule R B))))
    (hs : (p.quotSMulTopMap J).comp s = LinearMap.id) :
    ∃ ψ : (Fin q → R) →ₗ[R] A, ∀ x : LinearMap.ker π, α x - ψ x ∈ J • (⊤ : Submodule R A) := by
  let N : Submodule R B := Submodule.map i (J • (⊤ : Submodule R A))
  have hN_le : N ≤ LinearMap.ker p := by
    rw [LinearMap.exact_iff.mp hex]; rintro _ ⟨a, _, rfl⟩; exact ⟨a, rfl⟩
  let p_bar : (B ⧸ N) →ₗ[R] C := N.liftQ p hN_le
  have hmap_p : (J • (⊤ : Submodule R B)).map p = J • (⊤ : Submodule R C) := by
    rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hp]
  have hlift : ∀ c : C, ∃ b : B, p b = c ∧
      (J • (⊤ : Submodule R B)).mkQ b = s ((J • (⊤ : Submodule R C)).mkQ c) := fun c ↦ by
    obtain ⟨b₀, hb₀⟩ := Submodule.mkQ_surjective _ (s ((J • (⊤ : Submodule R C)).mkQ c))
    have hdiff : (J • (⊤ : Submodule R C)).mkQ (p b₀) = (J • (⊤ : Submodule R C)).mkQ c := by
      change p.quotSMulTopMap J ((J • (⊤ : Submodule R B)).mkQ b₀) = _
      rw [hb₀]; exact LinearMap.congr_fun hs _
    obtain ⟨b', hb', hpb'⟩ := Submodule.mem_map.mp
      (hmap_p.symm ▸ (Submodule.Quotient.eq _).mp hdiff.symm)
    refine ⟨b₀ + b', by simp [map_add, hpb'], ?_⟩
    rw [map_add, show (J • (⊤ : Submodule R B)).mkQ b' = 0 from
      (Submodule.Quotient.mk_eq_zero _).mpr hb', add_zero, hb₀]
  have huniq : ∀ {b₁ b₂ : B}, p b₁ = p b₂ →
      (J • (⊤ : Submodule R B)).mkQ b₁ = (J • (⊤ : Submodule R B)).mkQ b₂ →
      N.mkQ b₁ = N.mkQ b₂ := fun hp12 hq12 ↦ (Submodule.Quotient.eq N).mpr <| by
    rw [show N = LinearMap.range i ⊓ (J • (⊤ : Submodule R B)) from hinter.symm]
    exact ⟨(LinearMap.exact_iff.mp hex).symm ▸ by simp [LinearMap.mem_ker, map_sub, hp12],
      (Submodule.Quotient.eq _).mp hq12⟩
  choose lift_b hlift_p hlift_q using hlift
  let σ : C →ₗ[R] (B ⧸ N) :=
    { toFun := fun c ↦ N.mkQ (lift_b c)
      map_add' := fun _ _ ↦ (map_add N.mkQ _ _).symm ▸
        huniq (by simp [hlift_p]) (by simp [hlift_q, map_add])
      map_smul' := fun r c ↦ by
        rw [RingHom.id_apply, ← map_smul]
        exact huniq (by simp [hlift_p]) (by simp [hlift_q, map_smul]) }
  let d : (Fin q → R) →ₗ[R] (B ⧸ N) := N.mkQ.comp h - σ.comp π
  let b := Pi.basisFun R (Fin q)
  have hd_ker : ∀ j : Fin q, ∃ a : A, N.mkQ (i a) = d (b j) := fun j ↦ by
    obtain ⟨x, hx⟩ := Submodule.mkQ_surjective N (d (b j))
    have hpx : p x = 0 := (congrArg p_bar hx).trans <| by
      simp only [d, LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
      rw [show p_bar (σ (π (b j))) = π (b j) from hlift_p _,
        show p_bar (N.mkQ (h (b j))) = π (b j) from LinearMap.congr_fun hph (b j), sub_self]
    obtain ⟨a, rfl⟩ : x ∈ LinearMap.range i := by
      rw [← LinearMap.exact_iff.mp hex, LinearMap.mem_ker]; exact hpx
    exact ⟨a, hx⟩
  choose a_gen ha_gen using hd_ker
  let ψ : (Fin q → R) →ₗ[R] A := b.constr R a_gen
  have hψ_eq : N.mkQ.comp (i.comp ψ) = d := b.ext fun j ↦ by simp [ψ, b.constr_basis, ha_gen]
  refine ⟨ψ, fun x ↦ ?_⟩
  have hx_eq : N.mkQ (i (ψ x)) = N.mkQ (h x) := by
    simpa [d, LinearMap.mem_ker.mp x.2] using LinearMap.congr_fun hψ_eq (x : Fin q → R)
  rw [← hiα x] at hx_eq
  obtain ⟨a', ha', ha'_eq⟩ := Submodule.mem_map.mp
    (show i (α x - ψ x) ∈ N by rw [map_sub]; exact (Submodule.Quotient.eq N).mp hx_eq.symm)
  rwa [← hi ha'_eq]

variable [IsNoetherianRing R] [IsLocalRing R]

private lemma isFiniteLength_quot_maximalIdeal_pow (t : ℕ)
    (M : Type v₁) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsFiniteLength R (M ⧸ (maximalIdeal R ^ t • (⊤ : Submodule R M))) := by
  rcases eq_or_ne t 0 with rfl | ht
  · have : Subsingleton (M ⧸ (maximalIdeal R ^ 0 • (⊤ : Submodule R M))) :=
      Submodule.Quotient.subsingleton_iff.mpr <| eq_top_iff.mpr fun m _ ↦ by
        rw [pow_zero, Ideal.one_eq_top]
        simpa only [one_smul] using Submodule.smul_mem_smul
          (show (1 : R) ∈ (⊤ : Ideal R) from trivial) (Submodule.mem_top (x := m))
    exact .of_subsingleton
  · exact Ideal.isFiniteLength_quotient_smul_top_of_isMaximal_radical (maximalIdeal R ^ t) (by
      rw [Ideal.radical_pow _ ht, (maximalIdeal.isMaximal R).isPrime.radical]; infer_instance) M

/-- **Unified splitting-lifting lemma.** Over a commutative Noetherian local ring `(R, 𝔪)` and an
ideal `I ≤ 𝔪`, let `0 → A -i→ B -p→ C → 0` be a short exact sequence with `B` finitely generated.
If for every `t : ℕ`, `range i ⊓ (I ^ t • ⊤) = map i (I ^ t • ⊤)` and
`p.quotSMulTopMap (I ^ t)` admits an `R`-linear section, then `p` admits an `R`-linear section. -/
theorem Module.exists_section_of_forall_split_mod_pow
    {A : Type v₁} [AddCommGroup A] [Module R A]
    {B : Type v₂} [AddCommGroup B] [Module R B] [Module.Finite R B]
    {C : Type v₃} [AddCommGroup C] [Module R C] {I : Ideal R} (hI : I ≤ maximalIdeal R)
    {i : A →ₗ[R] B} {p : B →ₗ[R] C}
    (hi : Function.Injective i) (hp : Function.Surjective p) (hex : Function.Exact i p)
    (hinter : ∀ t : ℕ, LinearMap.range i ⊓ (I ^ t • (⊤ : Submodule R B)) =
      Submodule.map i (I ^ t • (⊤ : Submodule R A)))
    (hsplit : ∀ t : ℕ, ∃ s : (C ⧸ (I ^ t • (⊤ : Submodule R C))) →ₗ[R]
        (B ⧸ (I ^ t • (⊤ : Submodule R B))), (p.quotSMulTopMap (I ^ t)).comp s = LinearMap.id) :
    ∃ s : C →ₗ[R] B, p.comp s = LinearMap.id := by
  have : Module.Finite R C := Module.Finite.of_surjective p hp
  have : Module.Finite R A := Module.Finite.equiv (LinearEquiv.ofInjective i hi).symm
  obtain ⟨q, π, hπ⟩ := Module.Finite.exists_fin' R C
  let b := Pi.basisFun R (Fin q)
  choose b_gen hb_gen using fun j : Fin q ↦ hp (π (b j))
  let h : (Fin q → R) →ₗ[R] B := b.constr R b_gen
  have hph : p.comp h = π := b.ext fun j ↦ by simp [h, b.constr_basis, hb_gen]
  have hK_mem : ∀ x : LinearMap.ker π, h x ∈ LinearMap.range i := fun x ↦ by
    rw [← LinearMap.exact_iff.mp hex, LinearMap.mem_ker]
    simpa [LinearMap.mem_ker.mp x.2] using LinearMap.congr_fun hph (x : Fin q → R)
  choose α_fun hα_fun using hK_mem
  let α : LinearMap.ker π →ₗ[R] A :=
    { toFun := α_fun
      map_add' := fun x y ↦ hi (by rw [map_add, hα_fun, hα_fun, hα_fun]; exact map_add h x.1 y.1)
      map_smul' := fun r x ↦ hi (by rw [map_smul, hα_fun, hα_fun]; exact map_smul h r x.1) }
  have hiα : ∀ x : LinearMap.ker π, i (α x) = h x := hα_fun
  have : Module.Finite R (LinearMap.ker π) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  obtain ⟨r, k, hk⟩ := Module.Finite.exists_fin (R := R) (M := LinearMap.ker π)
  let ev : (LinearMap.ker π →ₗ[R] A) →ₗ[R] (Fin r → A) :=
    { toFun := fun f j ↦ f (k j), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hev : Function.Injective ev := fun _ _ h ↦ LinearMap.ext_on_range hk (fun j ↦ congrFun h j)
  have : Module.Finite R (LinearMap.ker π →ₗ[R] A) :=
    Module.Finite.equiv (LinearEquiv.ofInjective ev hev).symm
  obtain ⟨c, hAR⟩ := I.exists_pow_inf_eq_pow_smul (LinearMap.range ev)
  let precomp : ((Fin q → R) →ₗ[R] A) →ₗ[R] (LinearMap.ker π →ₗ[R] A) :=
    { toFun := fun ψ ↦ ψ.comp (LinearMap.ker π).subtype
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ rfl }
  let U : Submodule R (LinearMap.ker π →ₗ[R] A) := LinearMap.range precomp
  have hU_mem : ∀ n : ℕ, U.mkQ α ∈ I ^ n • (⊤ : Submodule R ((LinearMap.ker π →ₗ[R] A) ⧸ U)) := by
    intro n; obtain ⟨s_t, hs_t⟩ := hsplit (n + c)
    obtain ⟨ψ, hψ⟩ := exists_approx_of_section_mod hi hp hex (hinter (n + c)) hph hiα s_t hs_t
    have hev_mem : ev (α - precomp ψ) ∈
        I ^ (n + c) • (⊤ : Submodule R (Fin r → A)) ⊓ LinearMap.range ev :=
      ⟨(mem_smul_pi_iff _).mpr fun j ↦ hψ (k j), ⟨α - precomp ψ, rfl⟩⟩
    rw [hAR (n + c) (Nat.le_add_left c n), Nat.add_sub_cancel] at hev_mem
    have hev_smul : ev (α - precomp ψ) ∈
        Submodule.map ev (I ^ n • (⊤ : Submodule R (LinearMap.ker π →ₗ[R] A))) := by
      rw [Submodule.map_smul'', Submodule.map_top]
      exact Submodule.smul_mono le_rfl inf_le_right hev_mem
    obtain ⟨g, hg, hgev⟩ := Submodule.mem_map.mp hev_smul
    have hmk : U.mkQ (α - precomp ψ) = U.mkQ α := by
      rw [map_sub, show U.mkQ (precomp ψ) = 0 from (Submodule.Quotient.mk_eq_zero U).mpr ⟨ψ, rfl⟩,
        sub_zero]
    exact hmk ▸ map_smul_top_le_aux (I ^ n) U.mkQ (Submodule.mem_map_of_mem (hev hgev ▸ hg))
  have hI_ne : I ≠ ⊤ := fun htop ↦ (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp (htop ▸ hI))
  have hα_zero : U.mkQ α = 0 := by
    have hmem : U.mkQ α ∈ ⨅ n : ℕ, I ^ n • (⊤ : Submodule R ((LinearMap.ker π →ₗ[R] A) ⧸ U)) :=
      (Submodule.mem_iInf _).mpr hU_mem
    rwa [I.iInf_pow_smul_eq_bot_of_isLocalRing hI_ne, Submodule.mem_bot] at hmem
  obtain ⟨ψ, hψ⟩ := (Submodule.Quotient.mk_eq_zero U).mp hα_zero
  let h' : (Fin q → R) →ₗ[R] B := h - i.comp ψ
  have hK_le : LinearMap.ker π ≤ LinearMap.ker h' := fun x hx ↦ by
    rw [LinearMap.mem_ker]; change h x - i (ψ x) = 0
    rw [show ψ x = α ⟨x, hx⟩ from LinearMap.congr_fun hψ ⟨x, hx⟩, hiα ⟨x, hx⟩, sub_self]
  let eC := LinearMap.quotKerEquivOfSurjective π hπ
  refine ⟨((LinearMap.ker π).liftQ h' hK_le).comp eC.symm.toLinearMap, LinearMap.ext fun c ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hπ c
  have hsx : ((LinearMap.ker π).liftQ h' hK_le) (eC.symm (π x)) = h' x := by
    have he : eC ((LinearMap.ker π).mkQ x) = π x := rfl; rw [← he, eC.symm_apply_apply]; rfl
  change p (((LinearMap.ker π).liftQ h' hK_le) (eC.symm (π x))) = π x
  rw [hsx]; simp only [h', LinearMap.sub_apply, LinearMap.comp_apply, map_sub,
    hex.apply_apply_eq_zero, sub_zero]
  exact LinearMap.congr_fun hph x

/-- **Miyata's theorem (1967).** Over a commutative Noetherian local ring `(R, 𝔪)`, if
`0 → A -i→ B -p→ C → 0` is a short exact sequence with `B` finitely generated and `B ≃ₗ[R] A × C`,
then `p` admits an `R`-linear section `s : C →ₗ[R] B` (`p.comp s = LinearMap.id`). -/
theorem Module.exists_section_of_linearEquiv_prod
    {A : Type v₁} [AddCommGroup A] [Module R A]
    {B : Type v₂} [AddCommGroup B] [Module R B] [Module.Finite R B]
    {C : Type v₃} [AddCommGroup C] [Module R C] {i : A →ₗ[R] B} {p : B →ₗ[R] C}
    (hi : Function.Injective i) (hp : Function.Surjective p) (hex : Function.Exact i p)
    (he : Nonempty (B ≃ₗ[R] A × C)) :
    ∃ s : C →ₗ[R] B, p.comp s = LinearMap.id := by
  obtain ⟨e⟩ := he
  have : Module.Finite R A := Module.Finite.equiv (LinearEquiv.ofInjective i hi).symm
  have : Module.Finite R C := Module.Finite.of_surjective p hp
  have hstep : ∀ t : ℕ, Function.Injective (i.quotSMulTopMap (maximalIdeal R ^ t)) ∧
      ∃ s : (C ⧸ (maximalIdeal R ^ t • (⊤ : Submodule R C))) →ₗ[R]
          (B ⧸ (maximalIdeal R ^ t • (⊤ : Submodule R B))),
        (p.quotSMulTopMap (maximalIdeal R ^ t)).comp s = LinearMap.id := fun t ↦ by
    let J := maximalIdeal R ^ t; let i_t := i.quotSMulTopMap J; let p_t := p.quotSMulTopMap J
    have hp_t := p.quotSMulTopMap_surjective J hp
    have hker := LinearMap.ker_quotSMulTopMap_of_exact J hp hex
    let e_t := (e.quotSMulTopMap J).trans (LinearEquiv.quotSMulTopProd J A C)
    have hlen_ses := Module.length_eq_add_of_exact (LinearMap.range i_t).subtype p_t
      (Submodule.subtype_injective _) hp_t
      (LinearMap.exact_iff.mpr (by rw [Submodule.range_subtype, hker]))
    have hlen_i : Module.length R (A ⧸ (J • (⊤ : Submodule R A))) =
        Module.length R (LinearMap.range i_t) :=
      WithTop.add_right_cancel
        (Module.length_ne_top_iff.mpr (isFiniteLength_quot_maximalIdeal_pow t C))
        ((e_t.length_eq.trans length_prod_eq_add).symm.trans hlen_ses)
    have hi_t_inj : Function.Injective i_t := fun x y hxy ↦
      TauCeti.injective_of_surjective_of_length_eq i_t.surjective_rangeRestrict
        (hlen_i ▸ Module.length_ne_top_iff.mpr (isFiniteLength_quot_maximalIdeal_pow t A))
        hlen_i (Subtype.ext hxy)
    exact ⟨hi_t_inj, Module.exists_section_of_linearEquiv_prod_of_isFiniteLength
      hi_t_inj hp_t (LinearMap.exact_iff.mpr hker)
      (isFiniteLength_quot_maximalIdeal_pow t B) ⟨e_t⟩⟩
  exact Module.exists_section_of_forall_split_mod_pow le_rfl hi hp hex
    (fun t ↦ (LinearMap.injective_quotSMulTopMap_iff (maximalIdeal R ^ t) hi).mp (hstep t).1)
    (fun t ↦ (hstep t).2)

end SplittingLifting

section Witnesses

private local instance : IsLocalRing (ZMod 4) :=
  inferInstanceAs (IsLocalRing (ZMod (2 ^ 2)))

/-- Positive witness over `ZMod 4`: the split short exact sequence
`0 → ZMod 4 ⧸ (2) → (ZMod 4 ⧸ (2)) × (ZMod 4 ⧸ (2)) → ZMod 4 ⧸ (2) → 0` splits via Miyata's
theorem. -/
theorem Module.zmod4_split_witness :
    let Q := ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}
    ∃ s : Q →ₗ[ZMod 4] Q × Q, (LinearMap.snd (ZMod 4) Q Q).comp s = LinearMap.id := by
  intro Q
  exact Module.exists_section_of_linearEquiv_prod
    (i := LinearMap.inl (ZMod 4) Q Q) (p := LinearMap.snd (ZMod 4) Q Q)
    LinearMap.inl_injective LinearMap.snd_surjective
    (LinearMap.exact_iff.mpr (by ext ⟨a, b⟩; simp [eq_comm]))
    ⟨LinearEquiv.refl (ZMod 4) (Q × Q)⟩

/-- Sharpness witness over `ZMod 4`: the short exact sequence
`0 → Ideal.span {(2 : ZMod 4)} → ZMod 4 → ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)} → 0` admits no
`ZMod 4`-linear section. -/
theorem Module.zmod4_not_split_witness :
    let I : Ideal (ZMod 4) := Ideal.span {(2 : ZMod 4)}
    ¬ ∃ s : (ZMod 4 ⧸ I) →ₗ[ZMod 4] ZMod 4, I.mkQ.comp s = LinearMap.id := by
  intro I ⟨s, hs⟩
  have h1 : I.mkQ (s (I.mkQ 1)) = I.mkQ 1 := LinearMap.congr_fun hs (I.mkQ 1)
  have h2 : (2 : ZMod 4) • s (I.mkQ 1) = 0 := by
    rw [← map_smul, show (2 : ZMod 4) • I.mkQ 1 = 0 by
      rw [← map_smul, smul_eq_mul, mul_one]
      exact (Submodule.Quotient.mk_eq_zero I).mpr (Ideal.subset_span rfl), map_zero]
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp ((Submodule.Quotient.eq I).mp h1)
  have hval : s (I.mkQ 1) = 1 + 2 * c := by rw [sub_eq_iff_eq_add.mp hc, add_comm]
  rw [hval, smul_eq_mul] at h2
  have hne : ∀ x : ZMod 4, (2 : ZMod 4) * (1 + 2 * x) ≠ 0 := by decide
  exact hne c h2

/-- Companion sharpness witness: over `ZMod 4`, the middle term `ZMod 4` is not isomorphic to
`Ideal.span {(2 : ZMod 4)} × (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)})`. -/
theorem Module.zmod4_isEmpty_linearEquiv_prod :
    let I : Ideal (ZMod 4) := Ideal.span {(2 : ZMod 4)}
    IsEmpty (ZMod 4 ≃ₗ[ZMod 4] ↥I × (ZMod 4 ⧸ I)) := by
  intro I
  exact ⟨fun e ↦ Module.zmod4_not_split_witness
    (Module.exists_section_of_linearEquiv_prod
      I.injective_subtype (Submodule.mkQ_surjective I)
      (LinearMap.exact_subtype_mkQ I) ⟨e⟩)⟩

end Witnesses

