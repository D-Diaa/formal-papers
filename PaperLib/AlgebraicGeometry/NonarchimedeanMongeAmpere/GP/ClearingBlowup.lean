module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.BlowupComposition
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.RingTheory.Finiteness.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant

import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import TauCeti.AlgebraicGeometry.Blowup.AffineCharts
import TauCeti.AlgebraicGeometry.Blowup.AwayFromCenter
import TauCeti.AlgebraicGeometry.Blowup.BaseChange
import TauCeti.AlgebraicGeometry.Blowup.Restriction
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Restrict
import TauCeti.RingTheory.Ideal.AffineBlowup

/-!
# Denominator and Clearing Blowups for Rational Maps into Affine Schemes

Given an integral locally Noetherian proper `Spec R₀`-scheme `P`, a finite-type `R₀`-algebra
`B`, and an `R₀`-algebra homomorphism `ψ : B ⟶ K(P)` into the function field of `P`, this
module constructs:

1. The denominator ideal sheaf `denomIdeal` and clearing ideal sheaf `clearingIdeal` on `P`
   associated to a finite generating set of `B` over `R₀`.
2. An open subscheme `Ω ⊆ Bl_J(P)` (covered by the denominator affine blowup charts) together
   with a **proper** `Spec R₀`-morphism `g : Ω ⟶ Spec B` realizing `ψ` on rational functions.
3. For every nonempty open `W ⊆ P` carrying a morphism `gW : W ⟶ Spec B` compatible with `ψ`,
   `W` is disjoint from the blowup center `V(J)`, `q⁻¹(W) ⊆ Ω`, and `g` restricts to
   `q|_W ≫ gW`.

This is the core affine-domination step of Noetherian Nagata compactification (`NoetherianNagata`).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.Scheme.IdealSheafData TauCeti.AlgebraicGeometry reesAlgebra

namespace AlgebraicGeometry

universe u

/-! ### Auxiliary algebra and localization helpers -/

/-- Any blowup of an integral scheme along a nonzero ideal sheaf is dominant. -/
theorem isDominant_blowupToBase {P : Scheme.{u}} [IsIntegral P] {I : P.IdealSheafData}
    (hI : I ≠ ⊥) : IsDominant I.blowupToBase := by
  obtain ⟨U, hU, hdisj⟩ := exists_nonempty_disjoint_support_of_ne_bot hI
  have _ : IsIso (I.blowupToBase ∣_ U) :=
    I.isIso_blowupToBase_restrict_of_disjoint_support hdisj
  have hsub : (U : Set P) ⊆ Set.range I.blowupToBase := by
    intro x hx
    obtain ⟨y, hy⟩ := (I.blowupToBase ∣_ U).surjective ⟨x, hx⟩
    refine ⟨(I.blowupToBase ⁻¹ᵁ U).ι y, ?_⟩
    have h1 : (I.blowupToBase ∣_ U ≫ U.ι) y = x := congrArg (fun z : U ↦ (z : P)) hy
    rw [morphismRestrict_ι] at h1
    exact h1
  refine ⟨Dense.mono hsub ?_⟩
  exact U.isOpen.dense (Set.nonempty_coe_sort.mp hU)

/-- In a localization away from `f`, every element of the extension `I.map (algebraMap R S)` is
cleared into `I` by a power of `f`. -/
private theorem exists_pow_mul_mem_of_mem_map_away {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S] {f : R} [IsLocalization.Away f S] {I : Ideal R} {x : S}
    (hx : x ∈ I.map (algebraMap R S)) :
    ∃ (k : ℕ) (a : R), a ∈ I ∧ x * algebraMap R S (f ^ k) = algebraMap R S a := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    exact ⟨0, a, ha, by simp⟩
  | zero => exact ⟨0, 0, I.zero_mem, by simp⟩
  | add y z _ _ ihy ihz =>
    obtain ⟨k₁, a₁, ha₁, h₁⟩ := ihy
    obtain ⟨k₂, a₂, ha₂, h₂⟩ := ihz
    refine ⟨k₁ + k₂, a₁ * f ^ k₂ + a₂ * f ^ k₁,
      I.add_mem (I.mul_mem_right _ ha₁) (I.mul_mem_right _ ha₂), ?_⟩
    calc (y + z) * algebraMap R S (f ^ (k₁ + k₂))
        = (y * algebraMap R S (f ^ k₁)) * algebraMap R S (f ^ k₂) +
            (z * algebraMap R S (f ^ k₂)) * algebraMap R S (f ^ k₁) := by
          rw [pow_add, map_mul]; ring
      _ = algebraMap R S (a₁ * f ^ k₂ + a₂ * f ^ k₁) := by
          rw [h₁, h₂, map_add, map_mul, map_mul]
  | smul s y _ ihy =>
    obtain ⟨k, a, ha, h⟩ := ihy
    obtain ⟨⟨r, ⟨_, m, rfl⟩⟩, hs⟩ := IsLocalization.surj (Submonoid.powers f) s
    refine ⟨k + m, r * a, I.mul_mem_left r ha, ?_⟩
    have hs' : s * algebraMap R S (f ^ m) = algebraMap R S r := hs
    change (s * y) * algebraMap R S (f ^ (k + m)) = algebraMap R S (r * a)
    rw [pow_add, map_mul, map_mul]
    calc (s * y) * (algebraMap R S (f ^ k) * algebraMap R S (f ^ m))
        = (s * algebraMap R S (f ^ m)) * (y * algebraMap R S (f ^ k)) := by ring
      _ = algebraMap R S r * algebraMap R S a := by rw [hs', h]

/-- Surjectivity onto a localization away from `u`: if a ring homomorphism into `S` hits all
elements of `algebraMap R S` as well as an inverse of `algebraMap R S u`, it is surjective. -/
private theorem surjective_of_isLocalization_away {T R S : Type u} [CommRing T] [CommRing R]
    [CommRing S] [Algebra R S] {u : R} [IsLocalization.Away u S] (φ : T →+* S)
    (hbase : ∀ r : R, ∃ t : T, φ t = algebraMap R S r)
    (hinv : ∃ t : T, φ t * algebraMap R S u = 1) :
    Function.Surjective φ := by
  obtain ⟨t_inv, ht_inv⟩ := hinv
  intro s
  obtain ⟨⟨r, ⟨_, k, rfl⟩⟩, hs⟩ := IsLocalization.surj (Submonoid.powers u) s
  have hs' : s * algebraMap R S (u ^ k) = algebraMap R S r := hs
  obtain ⟨t_r, ht_r⟩ := hbase r
  refine ⟨t_r * t_inv ^ k, ?_⟩
  have hu : IsUnit (algebraMap R S (u ^ k)) := by
    rw [map_pow]
    exact (IsLocalization.Away.algebraMap_isUnit u).pow k
  apply hu.mul_right_cancel
  calc φ (t_r * t_inv ^ k) * algebraMap R S (u ^ k)
      = φ t_r * (φ t_inv * algebraMap R S u) ^ k := by
        rw [map_mul, map_pow, map_pow, mul_assoc, ← mul_pow]
    _ = algebraMap R S r := by rw [ht_r, ht_inv, one_pow, mul_one]
    _ = s * algebraMap R S (u ^ k) := hs'.symm

/-- Compatibility of `germToFunctionField` with restriction between two nonempty opens. -/
private lemma germToFunctionField_res {X : Scheme.{u}} [IsIntegral X] {U V : X.Opens}
    (hVU : V ≤ U) [hV : Nonempty V] (a : Γ(X, U)) :
    let _ : Nonempty U := ⟨⟨(Classical.arbitrary V).1, hVU (Classical.arbitrary V).2⟩⟩
    X.germToFunctionField V (X.presheaf.map (homOfLE hVU).op a) =
      X.germToFunctionField U a := by
  let _ : Nonempty U := ⟨⟨(Classical.arbitrary V).1, hVU (Classical.arbitrary V).2⟩⟩
  have h : X.presheaf.map (homOfLE hVU).op ≫ X.germToFunctionField V =
      X.germToFunctionField U := by
    simp [Scheme.germToFunctionField]
  exact ConcreteCategory.congr_hom h a

/-- Transport `Scheme.Hom.appLE` across an equality of morphisms. -/
private lemma appLE_congr {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g)
    (U : Y.Opens) (V : X.Opens) (e : V ≤ f ⁻¹ᵁ U) :
    f.appLE U V e = g.appLE U V (h ▸ e) := by
  subst h
  rfl

private lemma isAffineOpen_val {P : Scheme.{u}} (U : P.affineOpens) : IsAffineOpen U.1 :=
  U.2

private lemma appLE_top_top_eq_appTop {X Y : Scheme.{u}} (f : X ⟶ Y)
    (e : (⊤ : X.Opens) ≤ f ⁻¹ᵁ ⊤) :
    f.appLE ⊤ ⊤ e = f.appTop :=
  f.appLE_eq_app

private lemma ι_appLE_top_eq_topIso_inv {X : Scheme.{u}} (U : X.Opens)
    (e : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U) :
    U.ι.appLE U ⊤ e = U.topIso.inv := by
  rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
  exact congrArg X.presheaf.map (Subsingleton.elim _ _)

private lemma ι_appTop_topIso_hom {X : Scheme.{u}} (U : X.Opens) :
    U.ι.appTop ≫ U.topIso.hom = X.presheaf.map (homOfLE le_top).op := by
  change X.presheaf.map (homOfLE (x := U.ι ''ᵁ ⊤) le_top).op ≫
      X.presheaf.map (eqToHom U.ι_image_top.symm).op = X.presheaf.map (homOfLE le_top).op
  rw [← X.presheaf.map_comp]
  exact congrArg X.presheaf.map (Subsingleton.elim _ _)

private lemma homOfLE_appTop_topIso_hom {X : Scheme.{u}} {U V : X.Opens} (e : U ≤ V) :
    (X.homOfLE e).appTop ≫ U.topIso.hom = V.topIso.hom ≫ X.presheaf.map (homOfLE e).op := by
  exact X.restrictFunctorΓ.hom.naturality (homOfLE e).op

/-! ### Denominator and clearing ideal sheaves -/

section ClearingIdeal

variable (P : Scheme.{u}) [IsIntegral P] (s : Finset P.functionField)

/-- The denominator ideal of a finite set `s ⊆ K(P)` on an affine open `U` of `P`. -/
private def denomIdealAt (U : P.affineOpens) : Ideal Γ(P, U.1) := by
  classical
  exact if _ : Nonempty U.1 then
    { carrier := { a : Γ(P, U.1) | ∀ b ∈ s, ∃ c : Γ(P, U.1),
        P.germToFunctionField U.1 c = P.germToFunctionField U.1 a * b }
      zero_mem' := fun _ _ ↦ ⟨0, by simp⟩
      add_mem' := fun {a₁ a₂} h₁ h₂ b hb ↦ by
        obtain ⟨c₁, hc₁⟩ := h₁ b hb
        obtain ⟨c₂, hc₂⟩ := h₂ b hb
        exact ⟨c₁ + c₂, by simp [map_add, hc₁, hc₂, add_mul]⟩
      smul_mem' := fun r {a} ha b hb ↦ by
        obtain ⟨c, hc⟩ := ha b hb
        exact ⟨r * c, by simp [map_mul, hc, mul_assoc]⟩ }
  else ⊤

private lemma mem_denomIdealAt_iff {U : P.affineOpens} [hU : Nonempty U.1] {a : Γ(P, U.1)} :
    a ∈ denomIdealAt P s U ↔
      ∀ b ∈ s, ∃ c : Γ(P, U.1),
        P.germToFunctionField U.1 c = P.germToFunctionField U.1 a * b := by
  simp [denomIdealAt, hU]

/-- The denominator ideal sheaf of a finite set `s ⊆ K(P)` on an integral scheme `P`. -/
private def denomIdeal : P.IdealSheafData where
  ideal := denomIdealAt P s
  map_ideal_basicOpen U f := by
    classical
    let Uf : P.affineOpens := P.affineBasicOpen f
    have hleUf : Uf.1 ≤ U.1 := P.basicOpen_le f
    let res : Γ(P, U.1) ⟶ Γ(P, Uf.1) := P.presheaf.map (homOfLE hleUf).op
    change (denomIdealAt P s U).map res.hom = denomIdealAt P s Uf
    by_cases hUf : Nonempty Uf.1
    · have hU : Nonempty U.1 := ⟨⟨(Classical.arbitrary Uf.1).1,
        hleUf (Classical.arbitrary Uf.1).2⟩⟩
      let _ : Algebra Γ(P, U.1) Γ(P, Uf.1) := res.hom.toAlgebra
      have hloc : IsLocalization.Away f Γ(P, Uf.1) := U.2.isLocalization_basicOpen f
      apply le_antisymm
      · rw [Ideal.map_le_iff_le_comap]
        intro a ha
        rw [Ideal.mem_comap, mem_denomIdealAt_iff P s]
        intro b hb
        obtain ⟨c, hc⟩ := (mem_denomIdealAt_iff P s).mp ha b hb
        exact ⟨res c, by rw [germToFunctionField_res hleUf, germToFunctionField_res hleUf, hc]⟩
      · intro a' ha'
        obtain ⟨⟨a, ⟨_, k, rfl⟩⟩, ha_eq⟩ := IsLocalization.surj (Submonoid.powers f) a'
        have ha_eq' : a' * res (f ^ k) = res a := ha_eq
        have hstep : ∀ b : s, ∃ (m : ℕ) (c : Γ(P, U.1)),
            P.germToFunctionField U.1 c =
              P.germToFunctionField Uf.1 a' *
                P.germToFunctionField U.1 (f ^ m) * b.1 := by
          intro b
          obtain ⟨c', hc'⟩ := (mem_denomIdealAt_iff P s).mp ha' b.1 b.2
          obtain ⟨⟨c, ⟨_, m, rfl⟩⟩, hc_eq⟩ :=
            IsLocalization.surj (Submonoid.powers f) c'
          have hc_eq' : c' * res (f ^ m) = res c := hc_eq
          refine ⟨m, c, ?_⟩
          have hc_germ : P.germToFunctionField U.1 c =
              P.germToFunctionField Uf.1 c' *
                P.germToFunctionField U.1 (f ^ m) := by
            rw [← germToFunctionField_res hleUf c,
              ← germToFunctionField_res hleUf (f ^ m),
              ← map_mul, ← hc_eq']
          rw [hc_germ, hc']
          ring
        choose m c hmc using hstep
        let M : ℕ := Finset.univ.sup m
        have hfa_mem : f ^ M * a ∈ denomIdealAt P s U := by
          rw [mem_denomIdealAt_iff P s]
          intro b hb
          let b' : s := ⟨b, hb⟩
          have hle : m b' ≤ M := Finset.le_sup (Finset.mem_univ b')
          refine ⟨f ^ (M - m b') * f ^ k * c b', ?_⟩
          have ha_germ : P.germToFunctionField U.1 a =
              P.germToFunctionField Uf.1 a' *
                P.germToFunctionField U.1 (f ^ k) := by
            rw [← germToFunctionField_res hleUf a,
              ← germToFunctionField_res hleUf (f ^ k),
              ← map_mul, ← ha_eq']
          have hpow : f ^ (M - m b') * f ^ m b' = f ^ M := by
            rw [← pow_add, Nat.sub_add_cancel hle]
          calc P.germToFunctionField U.1 (f ^ (M - m b') * f ^ k * c b')
              = P.germToFunctionField U.1 (f ^ (M - m b')) *
                  P.germToFunctionField U.1 (f ^ k) *
                  (P.germToFunctionField Uf.1 a' *
                    P.germToFunctionField U.1 (f ^ m b') * b) := by
                simp only [map_mul, hmc b', b']
            _ = (P.germToFunctionField U.1 (f ^ (M - m b')) *
                  P.germToFunctionField U.1 (f ^ m b')) *
                  (P.germToFunctionField Uf.1 a' *
                    P.germToFunctionField U.1 (f ^ k)) * b := by ring
            _ = P.germToFunctionField U.1 (f ^ M * a) * b := by
                rw [← map_mul, hpow, ← ha_germ, ← map_mul]
        have hu : IsUnit (res (f ^ (M + k))) := by
          change IsUnit (algebraMap Γ(P, U.1) Γ(P, Uf.1) (f ^ (M + k)))
          rw [map_pow]
          exact (IsLocalization.Away.algebraMap_isUnit f).pow (M + k)
        obtain ⟨u, hu_eq⟩ := hu
        have ha'_eq : a' = (u⁻¹ : Γ(P, Uf.1)ˣ).val * res (f ^ M * a) := by
          have h1 : res (f ^ M * a) = res (f ^ (M + k)) * a' := by
            rw [pow_add, map_mul, map_mul, ← ha_eq']
            ring
          rw [h1, ← hu_eq, ← mul_assoc, Units.inv_mul, one_mul]
        rw [ha'_eq]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hfa_mem)
    · have hbot : Uf.1 = ⊥ := by
        ext x
        exact ⟨fun hx ↦ (hUf ⟨⟨x, hx⟩⟩).elim, False.elim⟩
      have hsub : Subsingleton Γ(P, Uf.1) := by
        rw [hbot]
        infer_instance
      ext x
      have hx0 : x = 0 := Subsingleton.elim x 0
      subst hx0
      exact ⟨fun _ ↦ Ideal.zero_mem _, fun _ ↦ Ideal.zero_mem _⟩

/-- The numerator ideal of `b ∈ K(P)` relative to `denomIdeal P s` on an affine open `U`. -/
private def numIdealAt (b : P.functionField) (U : P.affineOpens) : Ideal Γ(P, U.1) := by
  classical
  exact if _ : Nonempty U.1 then
    { carrier := { c : Γ(P, U.1) | ∃ a ∈ denomIdealAt P s U,
        P.germToFunctionField U.1 c = P.germToFunctionField U.1 a * b }
      zero_mem' := ⟨0, (denomIdealAt P s U).zero_mem, by simp⟩
      add_mem' := fun {c₁ c₂} ⟨a₁, ha₁, h₁⟩ ⟨a₂, ha₂, h₂⟩ ↦
        ⟨a₁ + a₂, (denomIdealAt P s U).add_mem ha₁ ha₂,
          by simp [map_add, h₁, h₂, add_mul]⟩
      smul_mem' := fun r {c} ⟨a, ha, hc⟩ ↦
        ⟨r * a, (denomIdealAt P s U).mul_mem_left r ha, by simp [map_mul, hc, mul_assoc]⟩ }
  else ⊤

private lemma mem_numIdealAt_iff {b : P.functionField} {U : P.affineOpens} [hU : Nonempty U.1]
    {c : Γ(P, U.1)} :
    c ∈ numIdealAt P s b U ↔
      ∃ a ∈ denomIdealAt P s U,
        P.germToFunctionField U.1 c = P.germToFunctionField U.1 a * b := by
  simp [numIdealAt, hU]

/-- The numerator ideal sheaf of `b ∈ K(P)` relative to `denomIdeal P s`. -/
private def numIdeal (b : P.functionField) : P.IdealSheafData where
  ideal := numIdealAt P s b
  map_ideal_basicOpen U f := by
    let Uf : P.affineOpens := P.affineBasicOpen f
    have hleUf : Uf.1 ≤ U.1 := P.basicOpen_le f
    let res : Γ(P, U.1) ⟶ Γ(P, Uf.1) := P.presheaf.map (homOfLE hleUf).op
    change (numIdealAt P s b U).map res.hom = numIdealAt P s b Uf
    by_cases hUf : Nonempty Uf.1
    · have hU : Nonempty U.1 := ⟨⟨(Classical.arbitrary Uf.1).1,
        hleUf (Classical.arbitrary Uf.1).2⟩⟩
      let _ : Algebra Γ(P, U.1) Γ(P, Uf.1) := res.hom.toAlgebra
      have hloc : IsLocalization.Away f Γ(P, Uf.1) := U.2.isLocalization_basicOpen f
      apply le_antisymm
      · rw [Ideal.map_le_iff_le_comap]
        intro c hc
        rw [Ideal.mem_comap, mem_numIdealAt_iff P s]
        obtain ⟨a, ha, hca⟩ := (mem_numIdealAt_iff P s).mp hc
        have ha' : res a ∈ denomIdealAt P s Uf := by
          have hmap : (denomIdealAt P s U).map res.hom = denomIdealAt P s Uf :=
            (denomIdeal P s).map_ideal_basicOpen U f
          rw [← hmap]
          exact Ideal.mem_map_of_mem _ ha
        exact ⟨res a, ha', by
          rw [germToFunctionField_res hleUf, germToFunctionField_res hleUf, hca]⟩
      · intro c' hc'
        obtain ⟨a', ha', hc'a'⟩ := (mem_numIdealAt_iff P s).mp hc'
        have ha'_map : a' ∈ (denomIdealAt P s U).map
            (algebraMap Γ(P, U.1) Γ(P, Uf.1)) := by
          have hmap : (denomIdealAt P s U).map res.hom = denomIdealAt P s Uf :=
            (denomIdeal P s).map_ideal_basicOpen U f
          exact hmap.symm ▸ ha'
        obtain ⟨k, a, haU, ha_eq⟩ := exists_pow_mul_mem_of_mem_map_away (f := f) ha'_map
        have ha_eq' : a' * res (f ^ k) = res a := ha_eq
        obtain ⟨⟨c₀, ⟨_, m, rfl⟩⟩, hc₀_eq⟩ :=
          IsLocalization.surj (Submonoid.powers f) c'
        have hc₀_eq' : c' * res (f ^ m) = res c₀ := hc₀_eq
        have hfc_mem : f ^ k * c₀ ∈ numIdealAt P s b U := by
          rw [mem_numIdealAt_iff P s]
          refine ⟨f ^ m * a, (denomIdealAt P s U).mul_mem_left _ haU, ?_⟩
          have hc₀_germ : P.germToFunctionField U.1 c₀ =
              P.germToFunctionField Uf.1 c' *
                P.germToFunctionField U.1 (f ^ m) := by
            rw [← germToFunctionField_res hleUf c₀,
              ← germToFunctionField_res hleUf (f ^ m),
              ← map_mul, ← hc₀_eq']
          have ha_germ : P.germToFunctionField U.1 a =
              P.germToFunctionField Uf.1 a' *
                P.germToFunctionField U.1 (f ^ k) := by
            rw [← germToFunctionField_res hleUf a,
              ← germToFunctionField_res hleUf (f ^ k),
              ← map_mul, ← ha_eq']
          simp only [map_mul, hc₀_germ, ha_germ, hc'a']
          ring
        have hu : IsUnit (res (f ^ (k + m))) := by
          change IsUnit (algebraMap Γ(P, U.1) Γ(P, Uf.1) (f ^ (k + m)))
          rw [map_pow]
          exact (IsLocalization.Away.algebraMap_isUnit f).pow (k + m)
        obtain ⟨u, hu_eq⟩ := hu
        have hc'_eq : c' = (u⁻¹ : Γ(P, Uf.1)ˣ).val * res (f ^ k * c₀) := by
          have h1 : res (f ^ k * c₀) = res (f ^ (k + m)) * c' := by
            rw [pow_add, map_mul, map_mul, ← hc₀_eq']
            ring
          rw [h1, ← hu_eq, ← mul_assoc, Units.inv_mul, one_mul]
        rw [hc'_eq]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hfc_mem)
    · have hbot : Uf.1 = ⊥ := by
        ext x
        exact ⟨fun hx ↦ (hUf ⟨⟨x, hx⟩⟩).elim, False.elim⟩
      have hsub : Subsingleton Γ(P, Uf.1) := by
        rw [hbot]
        infer_instance
      ext x
      have hx0 : x = 0 := Subsingleton.elim x 0
      subst hx0
      exact ⟨fun _ ↦ Ideal.zero_mem _, fun _ ↦ Ideal.zero_mem _⟩

/-- The clearing ideal sheaf `J = I_denom ⊔ ⨆ b ∈ s, I_num(b)` on `P`. -/
private def clearingIdeal : P.IdealSheafData :=
  denomIdeal P s ⊔ ⨆ b : s, numIdeal P s b.1

private lemma denomIdeal_le_clearingIdeal : denomIdeal P s ≤ clearingIdeal P s :=
  le_sup_left

private lemma numIdeal_le_clearingIdeal (b : s) : numIdeal P s b.1 ≤ clearingIdeal P s :=
  le_trans (le_iSup (fun b : s ↦ numIdeal P s b.1) b) le_sup_right

private lemma ideal_clearingIdeal (U : P.affineOpens) :
    (clearingIdeal P s).ideal U =
      denomIdealAt P s U ⊔ ⨆ b : s, numIdealAt P s b.1 U := by
  apply le_antisymm
  · have hsup : clearingIdeal P s ≤
        Scheme.IdealSheafData.ofIdeals
          (fun V ↦ denomIdealAt P s V ⊔ ⨆ b : s, numIdealAt P s b.1 V) := by
      refine sup_le ?_ (iSup_le fun b ↦ ?_)
      · rw [Scheme.IdealSheafData.le_ofIdeals_iff]
        intro V
        exact le_sup_left
      · rw [Scheme.IdealSheafData.le_ofIdeals_iff]
        intro V
        exact le_trans (le_iSup (fun b : s ↦ numIdealAt P s b.1 V) b) le_sup_right
    exact (hsup U).trans (Scheme.IdealSheafData.ideal_ofIdeals_le _ U)
  · refine sup_le (denomIdeal_le_clearingIdeal P s U)
      (iSup_le fun b ↦ numIdeal_le_clearingIdeal P s b U)

/-- Every nonempty affine open of an integral scheme has a nonzero element in `denomIdeal P s`. -/
private theorem exists_ne_zero_mem_denomIdealAt {U : P.affineOpens} [hU : Nonempty U.1] :
    ∃ a : Γ(P, U.1), a ≠ 0 ∧ a ∈ denomIdealAt P s U := by
  have hfrac : IsFractionRing Γ(P, U.1) P.functionField :=
    functionField_isFractionRing_of_isAffineOpen P U.1 U.2
  have hpt : ∀ b : s, ∃ (d c : Γ(P, U.1)), d ≠ 0 ∧
      P.germToFunctionField U.1 c = P.germToFunctionField U.1 d * b.1 := by
    intro b
    obtain ⟨⟨c, ⟨d, hd⟩⟩, hcd⟩ := IsLocalization.surj (nonZeroDivisors Γ(P, U.1)) b.1
    refine ⟨d, c, mem_nonZeroDivisors_iff_ne_zero.mp hd, ?_⟩
    have halg : ∀ r : Γ(P, U.1), algebraMap Γ(P, U.1) P.functionField r =
        P.germToFunctionField U.1 r := fun _ ↦ rfl
    rw [← halg c, ← halg d, mul_comm, ← hcd]
  choose d c hd hcd using hpt
  classical
  refine ⟨∏ b : s, d b, Finset.prod_ne_zero_iff.mpr fun b _ ↦ hd b, ?_⟩
  rw [mem_denomIdealAt_iff P s]
  intro b hb
  let b₀ : s := ⟨b, hb⟩
  refine ⟨(∏ x ∈ Finset.univ.erase b₀, d x) * c b₀, ?_⟩
  have hprod : ∏ x : s, d x = (∏ x ∈ Finset.univ.erase b₀, d x) * d b₀ := by
    rw [mul_comm, Finset.mul_prod_erase _ _ (Finset.mem_univ b₀)]
  rw [hprod, map_mul, map_mul, hcd b₀, mul_assoc]

private theorem clearingIdeal_ne_bot : clearingIdeal P s ≠ ⊥ := by
  obtain ⟨U, hU⟩ : ∃ U : P.affineOpens, Nonempty U.1 := by
    obtain ⟨x⟩ := (inferInstance : Nonempty P)
    obtain ⟨U, hU, hx, -⟩ :=
      exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : P.Opens) from trivial)
    exact ⟨⟨U, hU⟩, ⟨⟨x, hx⟩⟩⟩
  obtain ⟨a, ha0, ha⟩ := exists_ne_zero_mem_denomIdealAt P s (U := U)
  intro hbot
  have hmem : a ∈ (clearingIdeal P s).ideal U := denomIdeal_le_clearingIdeal P s U ha
  rw [hbot] at hmem
  exact ha0 (Ideal.mem_bot.mp hmem)

end ClearingIdeal

/-! ### Blowup charts, glued morphism to `Spec B`, and properness -/

section BlowupCharts

/-- Affine blowup chart morphism `Spec (J(U)[J(U)/d]) ⟶ Bl_J(P)` over an affine open `U`. -/
private def clearingChart {P : Scheme.{u}} {J : P.IdealSheafData} (U : P.affineOpens)
    {d : Γ(P, U.1)} (hd : d ∈ J.ideal U) :
    Spec (.of ((J.ideal U).affineBlowup d (Localization.Away d))) ⟶ J.blowup :=
  affineBlowupι (Localization.Away d) hd ≫ J.blowupChart (isAffineOpen_val U)

private instance isOpenImmersion_clearingChart {P : Scheme.{u}} {J : P.IdealSheafData}
    (U : P.affineOpens) {d : Γ(P, U.1)} (hd : d ∈ J.ideal U) :
    IsOpenImmersion (clearingChart U hd) := by
  dsimp only [clearingChart]
  exact IsOpenImmersion.comp (affineBlowupι (Localization.Away d) hd)
    (J.blowupChart (isAffineOpen_val U))

private lemma opensRange_clearingChart_le {P : Scheme.{u}} {J : P.IdealSheafData}
    (U : P.affineOpens) {d : Γ(P, U.1)} (hd : d ∈ J.ideal U) :
    (clearingChart U hd).opensRange ≤ J.blowupToBase ⁻¹ᵁ U.1 := by
  rw [← J.opensRange_blowupChart (isAffineOpen_val U)]
  rintro _ ⟨y, rfl⟩
  exact ⟨affineBlowupι (Localization.Away d) hd y, rfl⟩

private lemma clearingChart_blowupToBase {P : Scheme.{u}} {J : P.IdealSheafData}
    (U : P.affineOpens) {d : Γ(P, U.1)} (hd : d ∈ J.ideal U) :
    clearingChart U hd ≫ J.blowupToBase =
      Spec.map (CommRingCat.ofHom
        (algebraMap Γ(P, U.1) ((J.ideal U).affineBlowup d (Localization.Away d)))) ≫
        (isAffineOpen_val U).fromSpec := by
  dsimp only [clearingChart]
  rw [Category.assoc, J.blowupChart_blowupToBase (isAffineOpen_val U),
    toSpecCoeff_reesAlgebra, Category.assoc, affineBlowupι_toSpecZero_assoc]

/-- Transport of a section `r ∈ J(U)[J(U)/d]` to a section over
`(clearingChart U hd).opensRange`. -/
private def chartSectionHom {P : Scheme.{u}} {J : P.IdealSheafData} (U : P.affineOpens)
    {d : Γ(P, U.1)} (hd : d ∈ J.ideal U) :
    CommRingCat.of ((J.ideal U).affineBlowup d (Localization.Away d)) ⟶
      Γ(J.blowup, (clearingChart U hd).opensRange) :=
  (Scheme.ΓSpecIso (.of ((J.ideal U).affineBlowup d (Localization.Away d)))).inv ≫
    (clearingChart U hd).isoOpensRange.inv.appTop ≫
    (clearingChart U hd).opensRange.topIso.hom

/-- Abstract chart pullback identity: if an open immersion `ι : Spec R ⟶ Bl` satisfies
`ι ≫ q = Spec.map φ ≫ hU.fromSpec`, then `q.appLE U ι.opensRange` corresponds to `φ`. -/
private lemma appLE_eq_of_comp_fromSpec {P Bl : Scheme.{u}} (q : Bl ⟶ P)
    {U : P.Opens} (hU : IsAffineOpen U) {R : CommRingCat.{u}} (φ : Γ(P, U) ⟶ R)
    (ι : Spec R ⟶ Bl) [IsOpenImmersion ι] (hle : ι.opensRange ≤ q ⁻¹ᵁ U)
    (hιq : ι ≫ q = Spec.map φ ≫ hU.fromSpec) :
    q.appLE U ι.opensRange hle =
      φ ≫ (Scheme.ΓSpecIso R).inv ≫ ι.isoOpensRange.inv.appTop ≫
        ι.opensRange.topIso.hom := by
  let e := ι.isoOpensRange
  have hcomp : ι.opensRange.ι ≫ q = e.inv ≫ Spec.map φ ≫ hU.fromSpec := by
    rw [Iso.eq_inv_comp, ← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
    exact hιq
  have hfrom_le : (⊤ : (Spec Γ(P, U)).Opens) ≤ hU.fromSpec ⁻¹ᵁ U := by
    intro x _
    exact hU.range_fromSpec.le ⟨x, rfl⟩
  have hspec_le : (⊤ : (Spec R).Opens) ≤ (Spec.map φ ≫ hU.fromSpec) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage]
    exact (Spec.map φ).preimage_top.symm.le.trans (Scheme.Hom.preimage_mono _ hfrom_le)
  have htop_le : (⊤ : ι.opensRange.toScheme.Opens) ≤ (ι.opensRange.ι ≫ q) ⁻¹ᵁ U := by
    rw [Scheme.Hom.comp_preimage]
    exact (Scheme.Opens.ι_preimage_self _).symm.le.trans (Scheme.Hom.preimage_mono _ hle)
  have h1 : (ι.opensRange.ι ≫ q).appLE U ⊤ htop_le =
      hU.fromSpec.appLE U ⊤ hfrom_le ≫ (Spec.map φ).appTop ≫ e.inv.appTop := by
    have h2 : (e.inv ≫ Spec.map φ ≫ hU.fromSpec).appLE U ⊤ (hcomp ▸ htop_le) =
        hU.fromSpec.appLE U ⊤ hfrom_le ≫ (Spec.map φ).appTop ≫ e.inv.appTop := by
      have ha := Scheme.Hom.appLE_comp_appLE (Spec.map φ) hU.fromSpec U ⊤ ⊤ hfrom_le
        (Spec.map φ).preimage_top.symm.le
      have hb := Scheme.Hom.appLE_comp_appLE e.inv (Spec.map φ ≫ hU.fromSpec) U ⊤ ⊤
        hspec_le e.inv.preimage_top.symm.le
      rw [← hb, ← ha, appLE_top_top_eq_appTop, appLE_top_top_eq_appTop, Category.assoc]
    exact (appLE_congr hcomp U ⊤ htop_le).trans h2
  have hLHS : (ι.opensRange.ι ≫ q).appLE U ⊤ htop_le =
      q.appLE U ι.opensRange hle ≫ ι.opensRange.topIso.inv := by
    have ha := Scheme.Hom.appLE_comp_appLE ι.opensRange.ι q U ι.opensRange ⊤
      hle (Scheme.Opens.ι_preimage_self _).symm.le
    rw [← ha, ι_appLE_top_eq_topIso_inv]
  have hfrom : hU.fromSpec.appLE U ⊤ hfrom_le = (Scheme.ΓSpecIso Γ(P, U)).inv := by
    rw [Scheme.Hom.appLE, hU.fromSpec_app_self, Category.assoc,
      ← (Spec Γ(P, U)).presheaf.map_comp]
    trans (Scheme.ΓSpecIso Γ(P, U)).inv ≫
        (Spec Γ(P, U)).presheaf.map (𝟙 (op (⊤ : (Spec Γ(P, U)).Opens)))
    · congr 1
    · rw [(Spec Γ(P, U)).presheaf.map_id, Category.comp_id]
  have hspec : (Scheme.ΓSpecIso Γ(P, U)).inv ≫ (Spec.map φ).appTop =
      φ ≫ (Scheme.ΓSpecIso R).inv :=
    (Scheme.ΓSpecIso_inv_naturality φ).symm
  apply (cancel_mono ι.opensRange.topIso.inv).mp
  rw [← hLHS, h1, hfrom, ← Category.assoc, hspec]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

/-- For `a ∈ Γ(P, U)`, pulling back `a` from `P` to `(clearingChart U hd).opensRange` agrees with
`chartSectionHom U hd (algebraMap _ _ a)`. -/
private lemma blowupToBase_appLE_eq_chartSectionHom {P : Scheme.{u}} {J : P.IdealSheafData}
    (U : P.affineOpens) {d : Γ(P, U.1)} (hd : d ∈ J.ideal U)
    (a : Γ(P, U.1)) :
    J.blowupToBase.appLE U.1 (clearingChart U hd).opensRange
      (opensRange_clearingChart_le U hd) a =
      chartSectionHom U hd (algebraMap Γ(P, U.1) _ a) := by
  have h := appLE_eq_of_comp_fromSpec J.blowupToBase (isAffineOpen_val U)
    (CommRingCat.ofHom (algebraMap Γ(P, U.1) _)) (clearingChart U hd)
    (opensRange_clearingChart_le U hd) (clearingChart_blowupToBase U hd)
  exact ConcreteCategory.congr_hom h a

/-- On a nonempty chart `(clearingChart U hd).opensRange`, `d` is nonzero in `Γ(P, U)`. -/
private lemma ne_zero_of_nonempty_clearingChart {P : Scheme.{u}} {J : P.IdealSheafData}
    (U : P.affineOpens) {d : Γ(P, U.1)} (hd : d ∈ J.ideal U)
    (hne : Nonempty (clearingChart U hd).opensRange) :
    d ≠ 0 := by
  intro hd0
  subst hd0
  have h01 : (0 : Localization.Away (0 : Γ(P, U.1))) = 1 := by
    have hu : IsUnit (algebraMap Γ(P, U.1) (Localization.Away (0 : Γ(P, U.1))) 0) :=
      IsLocalization.Away.algebraMap_isUnit (0 : Γ(P, U.1))
    rw [map_zero] at hu
    simpa only [zero_mul] using hu.mul_val_inv
  have hsubB :
      Subsingleton ((J.ideal U).affineBlowup 0 (Localization.Away (0 : Γ(P, U.1)))) := by
    refine ⟨fun x y ↦ Subtype.ext ?_⟩
    exact (subsingleton_of_zero_eq_one h01).elim x.1 y.1
  obtain ⟨⟨_, y, rfl⟩⟩ := hne
  exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (by
    have : (1 : (J.ideal U).affineBlowup 0 (Localization.Away (0 : Γ(P, U.1)))) = 0 :=
      Subsingleton.elim 1 0
    rw [this]; exact y.asIdeal.zero_mem) isUnit_one)

/-- Germ computation for `chartSectionHom U hd (divBy c d)` when `germ c = germ d * b`. -/
private lemma germ_chartSectionHom_divBy {P : Scheme.{u}} [IsIntegral P] {J : P.IdealSheafData}
    (hJ : J ≠ ⊥) (U : P.affineOpens)
    {d c : Γ(P, U.1)} (hd : d ∈ J.ideal U) (hc : c ∈ J.ideal U)
    {b : P.functionField}
    [hUne : Nonempty U.1] [hne : Nonempty (clearingChart U hd).opensRange]
    (hcd : P.germToFunctionField U.1 c = P.germToFunctionField U.1 d * b) :
    let _ : IsIntegral J.blowup := isIntegral_blowup hJ
    let _ : IsDominant J.blowupToBase := isDominant_blowupToBase hJ
    J.blowup.germToFunctionField (clearingChart U hd).opensRange
      (chartSectionHom U hd ⟨TauCeti.Localization.divBy c d, Ideal.divBy_mem_affineBlowup hc⟩) =
      J.blowupToBase.functionFieldMap b := by
  let _ : IsIntegral J.blowup := isIntegral_blowup hJ
  let _ : IsDominant J.blowupToBase := isDominant_blowupToBase hJ
  have hle : (clearingChart U hd).opensRange ≤ J.blowupToBase ⁻¹ᵁ U.1 :=
    opensRange_clearingChart_le U hd
  let u : (J.ideal U).affineBlowup d (Localization.Away d) :=
    ⟨TauCeti.Localization.divBy c d, Ideal.divBy_mem_affineBlowup hc⟩
  have hmulR : algebraMap Γ(P, U.1) _ d * u = algebraMap Γ(P, U.1) _ c := by
    apply Subtype.ext
    simp [u]
  have hmul : J.blowupToBase.appLE U.1 (clearingChart U hd).opensRange hle d *
      chartSectionHom U hd u =
      J.blowupToBase.appLE U.1 (clearingChart U hd).opensRange hle c := by
    rw [blowupToBase_appLE_eq_chartSectionHom U hd d,
      blowupToBase_appLE_eq_chartSectionHom U hd c, ← map_mul, hmulR]
  have happ_germ : ∀ r : Γ(P, U.1),
      J.blowup.germToFunctionField (clearingChart U hd).opensRange
        (J.blowupToBase.appLE U.1 (clearingChart U hd).opensRange hle r) =
        J.blowupToBase.functionFieldMap (P.germToFunctionField U.1 r) := by
    intro r
    have ⟨⟨z, hz⟩⟩ := hne
    have hpre_ne : Nonempty (J.blowupToBase ⁻¹ᵁ U.1) := ⟨⟨z, hle hz⟩⟩
    have h : J.blowupToBase.appLE U.1 (clearingChart U hd).opensRange hle ≫
        J.blowup.germToFunctionField (clearingChart U hd).opensRange =
        P.germToFunctionField U.1 ≫ J.blowupToBase.functionFieldMap := by
      rw [Scheme.Hom.appLE, Category.assoc]
      have hres : J.blowup.presheaf.map (homOfLE hle).op ≫
          J.blowup.germToFunctionField (clearingChart U hd).opensRange =
          J.blowup.germToFunctionField (J.blowupToBase ⁻¹ᵁ U.1) := by
        simp [Scheme.germToFunctionField]
      rw [hres, Scheme.Hom.germToFunctionField_functionFieldMap]
    exact ConcreteCategory.congr_hom h r
  have hgmul : J.blowupToBase.functionFieldMap (P.germToFunctionField U.1 d) *
      J.blowup.germToFunctionField (clearingChart U hd).opensRange (chartSectionHom U hd u) =
      J.blowupToBase.functionFieldMap (P.germToFunctionField U.1 d) *
        J.blowupToBase.functionFieldMap b := by
    calc J.blowupToBase.functionFieldMap (P.germToFunctionField U.1 d) *
          J.blowup.germToFunctionField (clearingChart U hd).opensRange (chartSectionHom U hd u)
        = J.blowup.germToFunctionField (clearingChart U hd).opensRange
            (J.blowupToBase.appLE U.1 (clearingChart U hd).opensRange hle d *
              chartSectionHom U hd u) := by rw [map_mul, happ_germ]
      _ = J.blowup.germToFunctionField (clearingChart U hd).opensRange
            (J.blowupToBase.appLE U.1 (clearingChart U hd).opensRange hle c) := by rw [hmul]
      _ = J.blowupToBase.functionFieldMap (P.germToFunctionField U.1 c) := happ_germ c
      _ = _ := by rw [hcd, map_mul]
  have hd_ne : d ≠ 0 := ne_zero_of_nonempty_clearingChart U hd hne
  have hgd_ne : J.blowupToBase.functionFieldMap (P.germToFunctionField U.1 d) ≠ 0 := by
    intro h0
    have h1 : P.germToFunctionField U.1 d = 0 :=
      J.blowupToBase.functionFieldMap.hom.injective (h0.trans (map_zero _).symm)
    exact hd_ne (P.germToFunctionField_injective U.1 (h1.trans (map_zero _).symm))
  exact mul_left_cancel₀ hgd_ne hgmul

/-- Basic open of `chartSectionHom U hd (divBy a d)` equals the overlap of the `d`-chart and the
`a`-chart. -/
private lemma basicOpen_chartSectionHom_divBy {P : Scheme.{u}} {J : P.IdealSheafData}
    (U : P.affineOpens) {d a : Γ(P, U.1)}
    (hd : d ∈ J.ideal U) (ha : a ∈ J.ideal U) :
    J.blowup.basicOpen
        (chartSectionHom U hd
          ⟨TauCeti.Localization.divBy a d, Ideal.divBy_mem_affineBlowup ha⟩) =
      (clearingChart U hd).opensRange ⊓ (clearingChart U ha).opensRange := by
  let R : CommRingCat.{u} :=
    CommRingCat.of ((J.ideal U).affineBlowup d (Localization.Away d))
  let ιd : Spec R ⟶ J.blowup := clearingChart U hd
  let ιa := clearingChart U ha
  let u : (J.ideal U).affineBlowup d (Localization.Away d) :=
    ⟨TauCeti.Localization.divBy a d, Ideal.divBy_mem_affineBlowup ha⟩
  have hpre : ιd ⁻¹ᵁ ιa.opensRange = PrimeSpectrum.basicOpen u := by
    dsimp only [ιd, ιa, clearingChart]
    rw [Scheme.Hom.comp_preimage, Scheme.Hom.opensRange_comp,
      Scheme.Hom.preimage_image_eq, opensRange_affineBlowupι,
      affineBlowupι_preimage_basicOpen]
  have hsec : ιd ⁻¹ᵁ J.blowup.basicOpen (chartSectionHom U hd u) =
      PrimeSpectrum.basicOpen u := by
    have hpre_top : ιd ⁻¹ᵁ ιd.opensRange = ⊤ := by
      ext x
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩
    have h1 : ιd.appLE ιd.opensRange ⊤ (by rw [hpre_top]) =
        ιd.opensRange.topIso.inv ≫ ιd.isoOpensRange.hom.appTop := by
      have hfac : ιd = ιd.isoOpensRange.hom ≫ ιd.opensRange.ι :=
        (Scheme.Hom.isoOpensRange_hom_ι ιd).symm
      have h2 := appLE_congr hfac ιd.opensRange ⊤ (by rw [hpre_top])
      have h3 := Scheme.Hom.appLE_comp_appLE ιd.isoOpensRange.hom ιd.opensRange.ι
        ιd.opensRange ⊤ ⊤ (Scheme.Opens.ι_preimage_self _).symm.le
        ιd.isoOpensRange.hom.preimage_top.symm.le
      rw [h2, ← h3, ι_appLE_top_eq_topIso_inv, appLE_top_top_eq_appTop]
    have hsec_eq : ιd.appLE ιd.opensRange ⊤ (by rw [hpre_top]) (chartSectionHom U hd u) =
        (Scheme.ΓSpecIso R).inv u := by
      rw [h1]
      have hcomp :
          chartSectionHom U hd ≫ (ιd.opensRange.topIso.inv ≫ ιd.isoOpensRange.hom.appTop) =
          (Scheme.ΓSpecIso R).inv := by
        change ((Scheme.ΓSpecIso R).inv ≫ ιd.isoOpensRange.inv.appTop ≫
            ιd.opensRange.topIso.hom) ≫
          (ιd.opensRange.topIso.inv ≫ ιd.isoOpensRange.hom.appTop) = (Scheme.ΓSpecIso R).inv
        rw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← Scheme.Hom.comp_appTop,
          Iso.hom_inv_id, Scheme.Hom.id_appTop, Category.comp_id]
      exact ConcreteCategory.congr_hom hcomp u
    have hpre_b : ιd ⁻¹ᵁ J.blowup.basicOpen (chartSectionHom U hd u) =
        (Spec R).basicOpen (ιd.appLE ιd.opensRange ⊤ (by rw [hpre_top])
          (chartSectionHom U hd u)) := by
      change ιd ⁻¹ᵁ J.blowup.basicOpen (chartSectionHom U hd u) =
        (Spec R).basicOpen ((Spec R).presheaf.map (homOfLE (by rw [hpre_top])).op
          (ιd.app ιd.opensRange (chartSectionHom U hd u)))
      rw [Scheme.basicOpen_res, Scheme.preimage_basicOpen, top_inf_eq]
    rw [hpre_b, hsec_eq]
    exact basicOpen_eq_of_affine (R := R) u
  have hle1 : J.blowup.basicOpen (chartSectionHom U hd u) ≤ ιd.opensRange :=
    J.blowup.basicOpen_le _
  have h1 := congrArg (ιd ''ᵁ ·) (hsec.trans hpre.symm)
  rwa [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.image_preimage_eq_opensRange_inf,
    inf_eq_right.mpr hle1] at h1

end BlowupCharts

/-- Type 1 local closed immersion check: over an affine open `V ≤ Ω`, the graph morphism `γ`
restricts to a closed immersion because `Ω.ι ∣_ V` is an isomorphism. -/
private lemma isClosedImmersion_restrict_of_le_opensRange
    {Bl Z : Scheme.{u}} {Ω : Bl.Opens} {p₂ : Z ⟶ Bl} {γ : Ω.toScheme ⟶ Z}
    (hγp₂ : γ ≫ p₂ = Ω.ι) {V : Bl.Opens} (hVaff : IsAffineOpen V)
    (hWaff : IsAffineOpen (p₂ ⁻¹ᵁ V)) (hleΩ : V ≤ Ω) :
    IsClosedImmersion (γ ∣_ (p₂ ⁻¹ᵁ V)) := by
  have _ : IsAffine (p₂ ⁻¹ᵁ V).toScheme := hWaff
  have _ : IsAffine V.toScheme := hVaff
  have hpre : γ ⁻¹ᵁ (p₂ ⁻¹ᵁ V) = Ω.ι ⁻¹ᵁ V := by
    rw [← Scheme.Hom.comp_preimage, hγp₂]
  have hι_iso : IsIso (Ω.ι ∣_ V) :=
    Ω.ι.isIso_morphismRestrict_of_le_opensRange
      (by rw [Scheme.Opens.opensRange_ι]; exact hleΩ)
  have hcomp_res : (γ ∣_ (p₂ ⁻¹ᵁ V)) ≫ (p₂ ∣_ V) =
      (Ω.toScheme.isoOfEq hpre).hom ≫ (Ω.ι ∣_ V) := by
    rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, morphismRestrict_ι_assoc,
      Category.assoc, morphismRestrict_ι, ← Category.assoc (Ω.toScheme.isoOfEq hpre).hom,
      Scheme.isoOfEq_hom_ι, hγp₂]
  have _ : IsAffine (γ ⁻¹ᵁ (p₂ ⁻¹ᵁ V)).toScheme :=
    isAffine_of_isAffineHom ((Ω.toScheme.isoOfEq hpre).hom ≫ (Ω.ι ∣_ V))
  have hiso : IsIso ((γ ∣_ (p₂ ⁻¹ᵁ V)) ≫ (p₂ ∣_ V)) := by
    rw [hcomp_res]
    infer_instance
  have hiso_app : IsIso ((p₂ ∣_ V).appTop ≫ (γ ∣_ (p₂ ⁻¹ᵁ V)).appTop) := by
    rw [← Scheme.Hom.comp_appTop]
    exact (Scheme.Γ.mapIso (asIso ((γ ∣_ (p₂ ⁻¹ᵁ V)) ≫ (p₂ ∣_ V))).op).isIso_hom
  have hsurj : Function.Surjective (γ ∣_ (p₂ ⁻¹ᵁ V)).appTop :=
    Function.Surjective.of_comp (g := (p₂ ∣_ V).appTop)
      (ConcreteCategory.bijective_of_isIso
        ((p₂ ∣_ V).appTop ≫ (γ ∣_ (p₂ ⁻¹ᵁ V)).appTop)).2
  exact IsClosedImmersion.of_surjective_of_isAffine _ hsurj

/-- Abstract Type 2 closed immersion check: if `Ω ⊓ V = D(u)` on an integral scheme `X` and `u`
has rational inverse `φ(x₀)`, then `γ|_{p₂⁻¹(V)}` is a closed immersion. -/
private lemma isClosedImmersion_restrict_of_basicOpen_eq
    {X : Scheme.{u}} [IsIntegral X] {Ω V : X.Opens} [Nonempty Ω] [Nonempty V]
    (hVaff : IsAffineOpen V) (uSec : Γ(X, V)) (hΩinf_eq : Ω ⊓ V = X.basicOpen uSec)
    {B : Type u} [CommRing B] (φ : B →+* Γ(X, Ω))
    (g : Ω.toScheme ⟶ Spec (.of B))
    (hg_app : (Scheme.ΓSpecIso (.of B)).inv ≫ g.appTop ≫ Ω.topIso.hom = CommRingCat.ofHom φ)
    {Z : Scheme.{u}} (p₁ : Z ⟶ Spec (.of B)) (p₂ : Z ⟶ X)
    (γ : Ω.toScheme ⟶ Z) (hγp₁ : γ ≫ p₁ = g) (hγp₂ : γ ≫ p₂ = Ω.ι)
    (hWaff : IsAffineOpen (p₂ ⁻¹ᵁ V))
    (x₀ : B) (hgerm : X.germToFunctionField V uSec * X.germToFunctionField Ω (φ x₀) = 1) :
    IsClosedImmersion (γ ∣_ (p₂ ⁻¹ᵁ V)) := by
  let W := p₂ ⁻¹ᵁ V
  have _ : IsAffine W.toScheme := hWaff
  have hpre : γ ⁻¹ᵁ W = Ω.ι ⁻¹ᵁ V := by
    rw [← Scheme.Hom.comp_preimage, hγp₂]
  obtain ⟨eOpen, heOpen_ι⟩ :
      ∃ e : (γ ⁻¹ᵁ W).toScheme ≅ (X.basicOpen uSec).toScheme,
        e.hom ≫ (X.basicOpen uSec).ι = (γ ⁻¹ᵁ W).ι ≫ Ω.ι := by
    refine ⟨Ω.toScheme.isoOfEq hpre ≪≫
        IsOpenImmersion.isoOfRangeEq ((Ω.ι ⁻¹ᵁ V).ι ≫ Ω.ι) (X.basicOpen uSec).ι (by
          rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
            Scheme.Opens.range_ι, Scheme.Opens.range_ι]
          change (Ω.ι '' (Ω.ι ⁻¹' (V : Set X))) = (X.basicOpen uSec : Set X)
          rw [Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι, Set.inter_comm]
          exact congrArg (SetLike.coe : X.Opens → Set X) hΩinf_eq), ?_⟩
    rw [Iso.trans_hom, Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac,
      Scheme.isoOfEq_hom_ι_assoc]
  have _ : IsAffine (X.basicOpen uSec).toScheme := hVaff.basicOpen uSec
  have _ : IsAffine (γ ⁻¹ᵁ W).toScheme := isAffine_of_isAffineHom eOpen.hom
  have _ : IsLocalization.Away uSec Γ(X, X.basicOpen uSec) :=
    hVaff.isLocalization_basicOpen uSec
  let isoTop : Γ(X, X.basicOpen uSec) ≅ Γ((γ ⁻¹ᵁ W).toScheme, ⊤) :=
    { hom := (X.basicOpen uSec).topIso.inv ≫ eOpen.hom.appTop
      inv := eOpen.inv.appTop ≫ (X.basicOpen uSec).topIso.hom
      hom_inv_id := by
        rw [Category.assoc, ← Scheme.Hom.comp_appTop_assoc, eOpen.inv_hom_id,
          Scheme.Hom.id_appTop, Category.id_comp, Iso.inv_hom_id]
      inv_hom_id := by
        rw [Category.assoc, Iso.hom_inv_id_assoc, ← Scheme.Hom.comp_appTop,
          eOpen.hom_inv_id, Scheme.Hom.id_appTop] }
  have hsurj : Function.Surjective (γ ∣_ W).appTop := by
    suffices hcomp_surj : Function.Surjective ((γ ∣_ W).appTop ≫ isoTop.inv).hom by
      have hbi := isoTop.commRingCatIsoToRingEquiv.symm.bijective
      intro y
      obtain ⟨t, ht⟩ := hcomp_surj (isoTop.inv y)
      exact ⟨t, hbi.1 ht⟩
    refine surjective_of_isLocalization_away (u := uSec)
      ((γ ∣_ W).appTop ≫ isoTop.inv).hom ?_ ?_
    · intro r
      refine ⟨(p₂ ∣_ V).appTop (V.topIso.inv r), ?_⟩
      have hcomm : (p₂ ∣_ V).appTop ≫ (γ ∣_ W).appTop ≫ isoTop.inv =
          V.topIso.hom ≫ X.presheaf.map (homOfLE (X.basicOpen_le uSec)).op := by
        rw [← Category.assoc, ← Scheme.Hom.comp_appTop]
        have hmor : eOpen.inv ≫ (γ ∣_ W) ≫ (p₂ ∣_ V) =
            X.homOfLE (X.basicOpen_le uSec) := by
          rw [← cancel_mono V.ι, Category.assoc, Category.assoc,
            morphismRestrict_ι, morphismRestrict_ι_assoc, hγp₂, ← heOpen_ι,
            Iso.inv_hom_id_assoc]
          simp
        have h1 := congrArg (fun f : (X.basicOpen uSec).toScheme ⟶ V.toScheme ↦ f.appTop) hmor
        have h2 : (eOpen.inv ≫ (γ ∣_ W) ≫ (p₂ ∣_ V)).appTop =
            ((γ ∣_ W) ≫ (p₂ ∣_ V)).appTop ≫ eOpen.inv.appTop := by simp
        have h3 : (X.homOfLE (X.basicOpen_le uSec)).appTop =
            V.topIso.hom ≫ X.presheaf.map (homOfLE (X.basicOpen_le uSec)).op ≫
              (X.basicOpen uSec).topIso.inv := by
          rw [← Category.assoc, Iso.eq_comp_inv]
          exact homOfLE_appTop_topIso_hom (X.basicOpen_le uSec)
        have h4 : ((γ ∣_ W) ≫ (p₂ ∣_ V)).appTop ≫ eOpen.inv.appTop =
            V.topIso.hom ≫ X.presheaf.map (homOfLE (X.basicOpen_le uSec)).op ≫
              (X.basicOpen uSec).topIso.inv :=
          h2.symm.trans (h1.trans h3)
        change ((γ ∣_ W) ≫ (p₂ ∣_ V)).appTop ≫
            (eOpen.inv.appTop ≫ (X.basicOpen uSec).topIso.hom) = _
        rw [← Category.assoc, h4, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have h := ConcreteCategory.congr_hom hcomm (V.topIso.inv r)
      have hinv : V.topIso.hom (V.topIso.inv r) = r := by
        simpa only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] using
          ConcreteCategory.congr_hom V.topIso.inv_hom_id r
      change ((γ ∣_ W).appTop ≫ isoTop.inv) ((p₂ ∣_ V).appTop (V.topIso.inv r)) =
        X.presheaf.map (homOfLE (X.basicOpen_le uSec)).op r
      rw [← CommRingCat.comp_apply (p₂ ∣_ V).appTop ((γ ∣_ W).appTop ≫ isoTop.inv),
        h, CommRingCat.comp_apply, hinv]
    · let t₀ : Γ(W.toScheme, ⊤) :=
        (W.ι ≫ p₁).appTop ((Scheme.ΓSpecIso (.of B)).inv x₀)
      refine ⟨t₀, ?_⟩
      have hleΩ_u : X.basicOpen uSec ≤ Ω := hΩinf_eq ▸ inf_le_left
      have ht₀_eq : ((γ ∣_ W).appTop ≫ isoTop.inv).hom t₀ =
          X.presheaf.map (homOfLE hleΩ_u).op (φ x₀) := by
        have hmor : eOpen.inv ≫ (γ ∣_ W) ≫ W.ι ≫ p₁ = X.homOfLE hleΩ_u ≫ g := by
          have hle_eq : eOpen.inv ≫ (γ ⁻¹ᵁ W).ι = X.homOfLE hleΩ_u := by
            rw [← cancel_mono Ω.ι, Category.assoc, ← heOpen_ι, Iso.inv_hom_id_assoc]
            simp
          calc eOpen.inv ≫ (γ ∣_ W) ≫ W.ι ≫ p₁
              = eOpen.inv ≫ ((γ ∣_ W) ≫ W.ι) ≫ p₁ := by simp [Category.assoc]
            _ = (eOpen.inv ≫ (γ ⁻¹ᵁ W).ι) ≫ (γ ≫ p₁) := by
                rw [morphismRestrict_ι]; simp [Category.assoc]
            _ = X.homOfLE hleΩ_u ≫ g := by rw [hle_eq, hγp₁]
        have h1 := congrArg (fun f : (X.basicOpen uSec).toScheme ⟶ Spec (.of B) ↦
          (Scheme.ΓSpecIso (.of B)).inv ≫ f.appTop ≫ (X.basicOpen uSec).topIso.hom) hmor
        have hLHS : (Scheme.ΓSpecIso (.of B)).inv ≫
            (eOpen.inv ≫ (γ ∣_ W) ≫ W.ι ≫ p₁).appTop ≫ (X.basicOpen uSec).topIso.hom =
            (Scheme.ΓSpecIso (.of B)).inv ≫ (W.ι ≫ p₁).appTop ≫
              (γ ∣_ W).appTop ≫ isoTop.inv := by
          change (Scheme.ΓSpecIso (.of B)).inv ≫
              (eOpen.inv ≫ (γ ∣_ W) ≫ W.ι ≫ p₁).appTop ≫ (X.basicOpen uSec).topIso.hom =
            (Scheme.ΓSpecIso (.of B)).inv ≫ (W.ι ≫ p₁).appTop ≫
              (γ ∣_ W).appTop ≫ eOpen.inv.appTop ≫ (X.basicOpen uSec).topIso.hom
          rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Category.assoc, Category.assoc]
        have hRHS : (Scheme.ΓSpecIso (.of B)).inv ≫
            (X.homOfLE hleΩ_u ≫ g).appTop ≫ (X.basicOpen uSec).topIso.hom =
            CommRingCat.ofHom φ ≫ X.presheaf.map (homOfLE hleΩ_u).op := by
          rw [Scheme.Hom.comp_appTop, Category.assoc g.appTop, homOfLE_appTop_topIso_hom hleΩ_u,
            ← Category.assoc g.appTop, ← Category.assoc (Scheme.ΓSpecIso (.of B)).inv, hg_app]
        rw [hLHS, hRHS] at h1
        have h2 := ConcreteCategory.congr_hom h1 x₀
        simp only [ConcreteCategory.comp_apply, CommRingCat.hom_ofHom] at h2
        exact h2
      rw [ht₀_eq]
      by_cases hbne : Nonempty (X.basicOpen uSec)
      · change X.presheaf.map (homOfLE hleΩ_u).op (φ x₀) *
            X.presheaf.map (homOfLE (X.basicOpen_le uSec)).op uSec = 1
        apply X.germToFunctionField_injective (X.basicOpen uSec)
        rw [map_mul, map_one, germToFunctionField_res hleΩ_u,
          germToFunctionField_res (X.basicOpen_le uSec), mul_comm]
        exact hgerm
      · have hbot : X.basicOpen uSec = ⊥ := by
          ext z
          exact ⟨fun hz ↦ (hbne ⟨⟨z, hz⟩⟩).elim, False.elim⟩
        have _ : Subsingleton Γ(X, X.basicOpen uSec) := by rw [hbot]; infer_instance
        exact Subsingleton.elim _ _
  exact IsClosedImmersion.of_surjective_of_isAffine _ hsurj

/-- Type 2 local closed immersion check: over a numerator chart `V = clearingChart U d` with
`d ∈ numIdeal b`, `Ω ∩ V = D(u)` is a principal affine open whose inverted section `u` has
inverse in the image of `Γ(W) ⟶ Γ(γ⁻¹(W))`, so `γ|_W` is a closed immersion. -/
private lemma isClosedImmersion_restrict_of_numIdeal
    {P : Scheme.{u}} [IsIntegral P] (s : Finset P.functionField)
    {J : P.IdealSheafData} (hJeq : J = clearingIdeal P s)
    [IsIntegral J.blowup] [IsDominant J.blowupToBase]
    {B : Type u} [CommRing B] (ψ : CommRingCat.of B ⟶ P.functionField)
    {Ω : J.blowup.Opens} [Nonempty Ω]
    (φ : B →+* Γ(J.blowup, Ω))
    (hφGerm : ∀ x : B, J.blowup.germToFunctionField Ω (φ x) =
      J.blowupToBase.functionFieldMap (ψ x))
    (g : Ω.toScheme ⟶ Spec (.of B))
    (hg_app : (Scheme.ΓSpecIso (.of B)).inv ≫ g.appTop ≫ Ω.topIso.hom = CommRingCat.ofHom φ)
    {Z : Scheme.{u}} (p₁ : Z ⟶ Spec (.of B)) (p₂ : Z ⟶ J.blowup)
    (γ : Ω.toScheme ⟶ Z) (hγp₁ : γ ≫ p₁ = g) (hγp₂ : γ ≫ p₂ = Ω.ι)
    (U : P.affineOpens) {d : Γ(P, U.1)} (hd_mem : d ∈ J.ideal U)
    {b : s} (hd : d ∈ numIdealAt P s b.1 U)
    {x₀ : B} (hx₀ : ψ x₀ = b.1)
    (hWaff : IsAffineOpen (p₂ ⁻¹ᵁ (clearingChart U hd_mem).opensRange))
    (hden_le : ∀ {a : Γ(P, U.1)} (ha : a ∈ denomIdealAt P s U),
      (clearingChart U (hJeq ▸ denomIdeal_le_clearingIdeal P s U ha)).opensRange ≤ Ω) :
    IsClosedImmersion (γ ∣_ (p₂ ⁻¹ᵁ (clearingChart U hd_mem).opensRange)) := by
  let V := (clearingChart U hd_mem).opensRange
  let W := p₂ ⁻¹ᵁ V
  have hVaff : IsAffineOpen V := isAffineOpen_opensRange (clearingChart U hd_mem)
  have _ : IsAffine W.toScheme := hWaff
  have hpre : γ ⁻¹ᵁ W = Ω.ι ⁻¹ᵁ V := by
    rw [← Scheme.Hom.comp_preimage, hγp₂]
  by_cases hVne : Nonempty V
  · have hU : Nonempty U.1 := by
      have ⟨⟨z, hz⟩⟩ := hVne
      exact ⟨⟨J.blowupToBase z, opensRange_clearingChart_le U hd_mem hz⟩⟩
    obtain ⟨a, ha_den, hda⟩ := (mem_numIdealAt_iff P s).mp hd
    have haJ : a ∈ J.ideal U := hJeq ▸ denomIdeal_le_clearingIdeal P s U ha_den
    let uSec : Γ(J.blowup, V) :=
      chartSectionHom U hd_mem
        ⟨TauCeti.Localization.divBy a d, Ideal.divBy_mem_affineBlowup haJ⟩
    have hgerm_u_b :
        J.blowup.germToFunctionField V uSec * J.blowupToBase.functionFieldMap b.1 = 1 := by
      have ha_ne : a ≠ 0 := by
        intro ha0
        have hd0 : d = 0 := P.germToFunctionField_injective U.1 (by
          rw [hda, ha0, map_zero, zero_mul])
        exact ne_zero_of_nonempty_clearingChart U hd_mem hVne hd0
      have hga_ne :
          J.blowupToBase.functionFieldMap (P.germToFunctionField U.1 a) ≠ 0 := by
        intro h0
        have h1 : P.germToFunctionField U.1 a = 0 :=
          J.blowupToBase.functionFieldMap.hom.injective (h0.trans (map_zero _).symm)
        exact ha_ne (P.germToFunctionField_injective U.1 (h1.trans (map_zero _).symm))
      have hleV : V ≤ J.blowupToBase ⁻¹ᵁ U.1 := opensRange_clearingChart_le U hd_mem
      have hmulR : algebraMap Γ(P, U.1) _ d *
          (⟨TauCeti.Localization.divBy a d, Ideal.divBy_mem_affineBlowup haJ⟩ :
            (J.ideal U).affineBlowup d (Localization.Away d)) =
          algebraMap Γ(P, U.1) _ a := by
        apply Subtype.ext
        simp
      have hmulS : J.blowupToBase.appLE U.1 V hleV d * uSec =
          J.blowupToBase.appLE U.1 V hleV a := by
        rw [blowupToBase_appLE_eq_chartSectionHom U hd_mem d,
          blowupToBase_appLE_eq_chartSectionHom U hd_mem a]
        dsimp only [uSec]
        rw [← map_mul, hmulR]
      have happ_germ : ∀ r : Γ(P, U.1),
          J.blowup.germToFunctionField V (J.blowupToBase.appLE U.1 V hleV r) =
            J.blowupToBase.functionFieldMap (P.germToFunctionField U.1 r) := by
        intro r
        have ⟨⟨z, hz⟩⟩ := hVne
        have hpre_ne : Nonempty (J.blowupToBase ⁻¹ᵁ U.1) := ⟨⟨z, hleV hz⟩⟩
        have h : J.blowupToBase.appLE U.1 V hleV ≫ J.blowup.germToFunctionField V =
            P.germToFunctionField U.1 ≫ J.blowupToBase.functionFieldMap := by
          rw [Scheme.Hom.appLE, Category.assoc]
          have hres : J.blowup.presheaf.map (homOfLE hleV).op ≫
              J.blowup.germToFunctionField V =
              J.blowup.germToFunctionField (J.blowupToBase ⁻¹ᵁ U.1) := by
            simp [Scheme.germToFunctionField]
          rw [hres, Scheme.Hom.germToFunctionField_functionFieldMap]
        exact ConcreteCategory.congr_hom h r
      apply mul_left_cancel₀ hga_ne
      calc J.blowupToBase.functionFieldMap (P.germToFunctionField U.1 a) *
            (J.blowup.germToFunctionField V uSec * J.blowupToBase.functionFieldMap b.1)
          = (J.blowupToBase.functionFieldMap (P.germToFunctionField U.1 a) *
              J.blowupToBase.functionFieldMap b.1) *
              J.blowup.germToFunctionField V uSec := by ring
        _ = J.blowupToBase.functionFieldMap (P.germToFunctionField U.1 d) *
              J.blowup.germToFunctionField V uSec := by
            rw [← map_mul, ← hda]
        _ = J.blowup.germToFunctionField V
              (J.blowupToBase.appLE U.1 V hleV d * uSec) := by
            rw [map_mul, happ_germ]
        _ = J.blowupToBase.functionFieldMap (P.germToFunctionField U.1 a) * 1 := by
            rw [hmulS, happ_germ, mul_one]
    have hbasic_eq : J.blowup.basicOpen uSec =
        V ⊓ (clearingChart U haJ).opensRange :=
      basicOpen_chartSectionHom_divBy U hd_mem haJ
    have hΩinf_eq : Ω ⊓ V = J.blowup.basicOpen uSec := by
      apply le_antisymm
      · by_cases hOVne : Nonempty (Ω ⊓ V : J.blowup.Opens)
        · have hres_mul :
              J.blowup.presheaf.map (homOfLE (inf_le_right : Ω ⊓ V ≤ V)).op uSec *
                J.blowup.presheaf.map
                  (homOfLE (inf_le_left : Ω ⊓ V ≤ Ω)).op (φ x₀) = 1 := by
            apply J.blowup.germToFunctionField_injective (Ω ⊓ V)
            rw [map_mul, map_one, germToFunctionField_res inf_le_right,
              germToFunctionField_res inf_le_left, hφGerm x₀, hx₀]
            exact hgerm_u_b
          have hunit : IsUnit (J.blowup.presheaf.map
              (homOfLE (inf_le_right : Ω ⊓ V ≤ V)).op uSec) :=
            IsUnit.of_mul_eq_one _ hres_mul
          have hb := J.blowup.basicOpen_of_isUnit hunit
          rw [J.blowup.basicOpen_res] at hb
          rw [← hb]
          exact inf_le_right
        · intro z hz
          exact (hOVne ⟨⟨z, hz⟩⟩).elim
      · rw [hbasic_eq]
        exact le_inf (inf_le_right.trans (hden_le ha_den)) inf_le_left
    exact isClosedImmersion_restrict_of_basicOpen_eq hVaff uSec hΩinf_eq φ g hg_app
      p₁ p₂ γ hγp₁ hγp₂ hWaff x₀ (by rw [hφGerm x₀, hx₀]; exact hgerm_u_b)
  · have hVbot : V = ⊥ := by
      ext z
      exact ⟨fun hz ↦ (hVne ⟨⟨z, hz⟩⟩).elim, False.elim⟩
    have hpre_bot : γ ⁻¹ᵁ W = ⊥ := by
      rw [hpre, hVbot]
      rfl
    have _ : IsAffine (γ ⁻¹ᵁ W).toScheme := by
      rw [hpre_bot]
      exact isAffineOpen_bot Ω.toScheme
    have _ : Subsingleton Γ((γ ⁻¹ᵁ W).toScheme, ⊤) := by
      rw [hpre_bot]
      exact (Scheme.Opens.topIso
        (⊥ : Ω.toScheme.Opens)).commRingCatIsoToRingEquiv.subsingleton
    exact IsClosedImmersion.of_surjective_of_isAffine _ fun y ↦ ⟨0, Subsingleton.elim _ y⟩

section ProperToSpec

variable {R₀ : Type u} [CommRing R₀] {P : Scheme.{u}} [IsIntegral P] [IsLocallyNoetherian P]
  (fP : P ⟶ Spec (.of R₀)) [IsProper fP]
  {B : Type u} [CommRing B] [Algebra R₀ B] [Algebra.FiniteType R₀ B]
  (ψ : CommRingCat.of B ⟶ P.functionField)

/-- Two morphisms from an integral scheme open `Ω` into `Spec R` coincide if their global-section
pullbacks agree after taking germs in the function field. -/
private lemma eq_of_germToFunctionField_appTop {Bl : Scheme.{u}} [IsIntegral Bl]
    (Ω : Bl.Opens) [Nonempty Ω] {R : CommRingCat.{u}} (f₁ f₂ : Ω.toScheme ⟶ Spec R)
    (h : (Scheme.ΓSpecIso R).inv ≫ f₁.appTop ≫ Ω.topIso.hom ≫ Bl.germToFunctionField Ω =
      (Scheme.ΓSpecIso R).inv ≫ f₂.appTop ≫ Ω.topIso.hom ≫ Bl.germToFunctionField Ω) :
    f₁ = f₂ := by
  have h_appTop : f₁.appTop = f₂.appTop := by
    apply (cancel_epi (Scheme.ΓSpecIso R).inv).mp
    ext r
    apply (ConcreteCategory.bijective_of_isIso Ω.topIso.hom).1
    apply Bl.germToFunctionField_injective Ω
    exact ConcreteCategory.congr_hom h r
  apply (ΓSpec.adjunction.homEquiv Ω.toScheme (op R)).symm.injective
  apply Quiver.Hom.unop_inj
  have h1 : (ΓSpec.adjunction.homEquiv Ω.toScheme (op R)).symm f₁ =
      ((Scheme.ΓSpecIso R).inv ≫ f₁.appTop).op := by
    rw [Adjunction.homEquiv_symm_apply]
    rfl
  have h2 : (ΓSpec.adjunction.homEquiv Ω.toScheme (op R)).symm f₂ =
      ((Scheme.ΓSpecIso R).inv ≫ f₂.appTop).op := by
    rw [Adjunction.homEquiv_symm_apply]
    rfl
  rw [h1, h2, h_appTop]

omit [IsLocallyNoetherian P] [IsProper fP] [Algebra.FiniteType R₀ B] in
/-- Compatibility with `Spec R₀` follows from the germ formula on a nonempty open `Ω`. -/
private lemma comp_specMap_eq_of_germ {Bl : Scheme.{u}} [IsIntegral Bl]
    {q : Bl ⟶ P} [IsDominant q] (Ω : Bl.Opens) [Nonempty Ω]
    (hψ : CommRingCat.ofHom (algebraMap R₀ B) ≫ ψ =
      (Scheme.ΓSpecIso (.of R₀)).inv ≫ fP.appTop ≫ P.germToFunctionField ⊤)
    (g : Ω.toScheme ⟶ Spec (.of B))
    (hg : (Scheme.ΓSpecIso (.of B)).inv ≫ g.appTop ≫ Ω.topIso.hom ≫
        Bl.germToFunctionField Ω = ψ ≫ q.functionFieldMap) :
    g ≫ Spec.map (CommRingCat.ofHom (algebraMap R₀ B)) = Ω.ι ≫ q ≫ fP := by
  refine eq_of_germToFunctionField_appTop Ω _ _ ?_
  have hLHS : (Scheme.ΓSpecIso (.of R₀)).inv ≫
      (g ≫ Spec.map (CommRingCat.ofHom (algebraMap R₀ B))).appTop ≫
      Ω.topIso.hom ≫ Bl.germToFunctionField Ω =
      CommRingCat.ofHom (algebraMap R₀ B) ≫ ψ ≫ q.functionFieldMap := by
    have hnat : (Scheme.ΓSpecIso (.of R₀)).inv ≫
        (Spec.map (CommRingCat.ofHom (algebraMap R₀ B))).appTop =
        CommRingCat.ofHom (algebraMap R₀ B) ≫ (Scheme.ΓSpecIso (.of B)).inv :=
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R₀ B))).symm
    calc (Scheme.ΓSpecIso (.of R₀)).inv ≫
          (g ≫ Spec.map (CommRingCat.ofHom (algebraMap R₀ B))).appTop ≫
          Ω.topIso.hom ≫ Bl.germToFunctionField Ω
        = ((Scheme.ΓSpecIso (.of R₀)).inv ≫
            (Spec.map (CommRingCat.ofHom (algebraMap R₀ B))).appTop) ≫
            g.appTop ≫ Ω.topIso.hom ≫ Bl.germToFunctionField Ω := by
          rw [Scheme.Hom.comp_appTop, Category.assoc, Category.assoc]
      _ = CommRingCat.ofHom (algebraMap R₀ B) ≫
            ((Scheme.ΓSpecIso (.of B)).inv ≫ g.appTop ≫
              Ω.topIso.hom ≫ Bl.germToFunctionField Ω) := by
          rw [hnat, Category.assoc]
      _ = CommRingCat.ofHom (algebraMap R₀ B) ≫ ψ ≫ q.functionFieldMap := by rw [hg]
  have hRHS : (Scheme.ΓSpecIso (.of R₀)).inv ≫ (Ω.ι ≫ q ≫ fP).appTop ≫
      Ω.topIso.hom ≫ Bl.germToFunctionField Ω =
      CommRingCat.ofHom (algebraMap R₀ B) ≫ ψ ≫ q.functionFieldMap := by
    have htop : q.app ⊤ ≫ Bl.germToFunctionField (q ⁻¹ᵁ ⊤) =
        q.appTop ≫ Ω.ι.appTop ≫ Ω.topIso.hom ≫ Bl.germToFunctionField Ω := by
      rw [← Category.assoc Ω.ι.appTop, ι_appTop_topIso_hom Ω]
      change q.app ⊤ ≫ Bl.germToFunctionField (q ⁻¹ᵁ ⊤) =
        q.app ⊤ ≫ Bl.presheaf.map (homOfLE (show Ω ≤ q ⁻¹ᵁ ⊤ from by simp)).op ≫
          Bl.germToFunctionField Ω
      congr 1
      symm
      simp [Scheme.germToFunctionField]
    calc (Scheme.ΓSpecIso (.of R₀)).inv ≫ (Ω.ι ≫ q ≫ fP).appTop ≫
          Ω.topIso.hom ≫ Bl.germToFunctionField Ω
        = (Scheme.ΓSpecIso (.of R₀)).inv ≫ fP.appTop ≫
            (q.appTop ≫ Ω.ι.appTop ≫ Ω.topIso.hom ≫ Bl.germToFunctionField Ω) := by
          rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Category.assoc, Category.assoc]
      _ = (Scheme.ΓSpecIso (.of R₀)).inv ≫ fP.appTop ≫
            (q.app ⊤ ≫ Bl.germToFunctionField (q ⁻¹ᵁ ⊤)) := by rw [← htop]
      _ = ((Scheme.ΓSpecIso (.of R₀)).inv ≫ fP.appTop ≫ P.germToFunctionField ⊤) ≫
            q.functionFieldMap := by
          rw [← Scheme.Hom.germToFunctionField_functionFieldMap q ⊤,
            ← Category.assoc, ← Category.assoc,
            Category.assoc (Scheme.ΓSpecIso (.of R₀)).inv]
      _ = CommRingCat.ofHom (algebraMap R₀ B) ≫ ψ ≫ q.functionFieldMap := by
          rw [← hψ, Category.assoc]
  exact hLHS.trans hRHS.symm

/-- **Main affine clearing blowup theorem**: given a proper integral locally Noetherian
`Spec R₀`-scheme `P`, a finite-type `R₀`-algebra `B`, and a compatible homomorphism
`ψ : B ⟶ K(P)`, there exist a nonzero ideal sheaf `J` on `P`, a nonempty open `Ω ⊆ Bl_J(P)`,
and a proper `Spec R₀`-morphism `g : Ω ⟶ Spec B` realizing `ψ` on rational functions, such
that every nonempty open `W ⊆ P` admitting a compatible morphism `gW : W ⟶ Spec B` avoids `V(J)`,
satisfies `q⁻¹(W) ⊆ Ω`, and has `g|_{q⁻¹(W)} = q|_W ≫ gW`. -/
theorem exists_clearingBlowup_proper_to_spec
    (hψ : CommRingCat.ofHom (algebraMap R₀ B) ≫ ψ =
      (Scheme.ΓSpecIso (.of R₀)).inv ≫ fP.appTop ≫ P.germToFunctionField ⊤) :
    ∃ (J : P.IdealSheafData) (_ : J ≠ ⊥) (Ω : J.blowup.Opens) (_ : Nonempty Ω)
      (g : Ω.toScheme ⟶ Spec (.of B)),
      IsProper J.blowupToBase ∧
      IsIntegral J.blowup ∧
      IsProper g ∧
      g ≫ Spec.map (CommRingCat.ofHom (algebraMap R₀ B)) = Ω.ι ≫ J.blowupToBase ≫ fP ∧
      (∀ (_ : IsIntegral J.blowup) (_ : IsDominant J.blowupToBase),
        (Scheme.ΓSpecIso (.of B)).inv ≫ g.appTop ≫ Ω.topIso.hom ≫
          J.blowup.germToFunctionField Ω = ψ ≫ J.blowupToBase.functionFieldMap) ∧
      (∀ (W : P.Opens) [Nonempty W] (gW : W.toScheme ⟶ Spec (.of B)),
        (Scheme.ΓSpecIso (.of B)).inv ≫ gW.appTop ≫ W.topIso.hom ≫
          P.germToFunctionField W = ψ →
        ∃ (_ : Disjoint (W : Set P) (J.support : Set P))
          (hWΩ : J.blowupToBase ⁻¹ᵁ W ≤ Ω),
          J.blowup.homOfLE hWΩ ≫ g = (J.blowupToBase ∣_ W) ≫ gW) := by
  classical
  obtain ⟨sB, hsB⟩ := (inferInstance : Algebra.FiniteType R₀ B).out
  let s : Finset P.functionField := sB.image ψ.hom
  let J : P.IdealSheafData := clearingIdeal P s
  have hJne : J ≠ ⊥ := clearingIdeal_ne_bot P s
  have _ : IsIntegral J.blowup := isIntegral_blowup hJne
  have _ : IsDominant J.blowupToBase := isDominant_blowupToBase hJne
  have _ : IsProper J.blowupToBase := inferInstance
  let DenIdx := Σ U : P.affineOpens, denomIdealAt P s U
  let Uden : DenIdx → J.blowup.Opens := fun p ↦
    (clearingChart p.1 (denomIdeal_le_clearingIdeal P s p.1 p.2.2)).opensRange
  let Ω : J.blowup.Opens := ⨆ p : DenIdx, Uden p
  have hΩne : Nonempty Ω := by
    obtain ⟨x⟩ := (inferInstance : Nonempty P)
    obtain ⟨U₀, hU₀, hx₀, -⟩ :=
      exists_isAffineOpen_mem_and_subset (show x ∈ (⊤ : P.Opens) from trivial)
    let U : P.affineOpens := ⟨U₀, hU₀⟩
    have _ : Nonempty U.1 := ⟨⟨x, hx₀⟩⟩
    obtain ⟨a₀, ha₀_ne, ha₀_mem⟩ := exists_ne_zero_mem_denomIdealAt P s (U := U)
    have ha₀J : a₀ ∈ J.ideal U := denomIdeal_le_clearingIdeal P s U ha₀_mem
    have hnt_loc : Nontrivial (Localization.Away a₀) := by
      refine nontrivial_of_ne 0 1 fun h01 ↦ ?_
      have h := (IsLocalization.eq_iff_exists (Submonoid.powers a₀)
        (Localization.Away a₀)).mp (by simpa using h01 : algebraMap Γ(P, U.1) _ 0 =
          algebraMap Γ(P, U.1) _ 1)
      obtain ⟨⟨_, k, rfl⟩, hk⟩ := h
      rw [mul_zero, mul_one] at hk
      exact pow_ne_zero k ha₀_ne hk.symm
    have hnt_sub : Nontrivial ((J.ideal U).affineBlowup a₀ (Localization.Away a₀)) :=
      ⟨0, 1, fun h01 ↦ zero_ne_one (congrArg Subtype.val h01)⟩
    obtain ⟨y⟩ := PrimeSpectrum.nonempty_iff_nontrivial.mpr hnt_sub
    exact ⟨⟨clearingChart U ha₀J y,
      Opens.mem_iSup.mpr ⟨⟨U, ⟨a₀, ha₀_mem⟩⟩, ⟨y, rfl⟩⟩⟩⟩
  -- Step 1: On each denominator chart `Uden p`, every `x ∈ B` lifts with germ `q^*(ψ x)`.
  have hchart_lift : ∀ (p : DenIdx) (x : B),
      ∃ t : Γ(J.blowup, Uden p),
        ∀ (_ : Nonempty (Uden p)),
          J.blowup.germToFunctionField (Uden p) t =
            J.blowupToBase.functionFieldMap (ψ.hom x) := by
    intro p
    let S : Subalgebra R₀ B :=
      { carrier := { x : B | ∃ t : Γ(J.blowup, Uden p),
          ∀ (_ : Nonempty (Uden p)),
            J.blowup.germToFunctionField (Uden p) t =
              J.blowupToBase.functionFieldMap (ψ.hom x) }
        zero_mem' := ⟨0, fun _ ↦ by simp⟩
        one_mem' := ⟨1, fun _ ↦ by simp⟩
        add_mem' := fun {x₁ x₂} ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ ↦
          ⟨t₁ + t₂, fun hne ↦ by simp [map_add, h₁ hne, h₂ hne]⟩
        mul_mem' := fun {x₁ x₂} ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ ↦
          ⟨t₁ * t₂, fun hne ↦ by simp [map_mul, h₁ hne, h₂ hne]⟩
        algebraMap_mem' := fun r ↦ by
          refine ⟨(J.blowupToBase ≫ fP).appLE ⊤ (Uden p) (by simp)
            ((Scheme.ΓSpecIso (.of R₀)).inv r), fun hne ↦ ?_⟩
          have happ : (J.blowupToBase ≫ fP).appLE ⊤ (Uden p) (by simp) ≫
              J.blowup.germToFunctionField (Uden p) =
              fP.appTop ≫ P.germToFunctionField ⊤ ≫ J.blowupToBase.functionFieldMap := by
            rw [Scheme.Hom.germToFunctionField_functionFieldMap J.blowupToBase ⊤,
              ← Category.assoc]
            simp [Scheme.Hom.appLE, Scheme.Hom.appTop, Scheme.germToFunctionField]
          have h1 := ConcreteCategory.congr_hom happ ((Scheme.ΓSpecIso (.of R₀)).inv r)
          have h2 := ConcreteCategory.congr_hom hψ r
          simpa [CommRingCat.hom_comp, RingHom.comp_apply] using
            h1.trans (congrArg J.blowupToBase.functionFieldMap h2.symm) }
    have htop : S = ⊤ := by
      rw [eq_top_iff, ← hsB, Algebra.adjoin_le_iff]
      intro x hx
      by_cases hne : Nonempty (Uden p)
      · have hU : Nonempty p.1.1 := by
          obtain ⟨⟨z, hz⟩⟩ := hne
          exact ⟨⟨J.blowupToBase z, opensRange_clearingChart_le p.1 _ hz⟩⟩
        have hxmem : ψ.hom x ∈ s := Finset.mem_image_of_mem ψ.hom hx
        obtain ⟨c, hc⟩ := (mem_denomIdealAt_iff P s).mp p.2.2 (ψ.hom x) hxmem
        have hcJ : c ∈ J.ideal p.1 :=
          numIdeal_le_clearingIdeal P s ⟨ψ.hom x, hxmem⟩ p.1
            ((mem_numIdealAt_iff P s).mpr ⟨p.2.1, p.2.2, hc⟩)
        refine ⟨chartSectionHom p.1 (denomIdeal_le_clearingIdeal P s p.1 p.2.2)
          ⟨TauCeti.Localization.divBy c p.2.1, Ideal.divBy_mem_affineBlowup hcJ⟩,
          fun _ ↦ ?_⟩
        exact germ_chartSectionHom_divBy hJne p.1
          (denomIdeal_le_clearingIdeal P s p.1 p.2.2) hcJ hc
      · exact ⟨0, fun h ↦ (hne h).elim⟩
    intro x
    have hxS : x ∈ S := by rw [htop]; trivial
    exact hxS
  -- Step 2: Glue chart sections to a ring homomorphism `φ : B →+* Γ(J.blowup, Ω)`.
  choose tChart htChart using hchart_lift
  have hglue : ∀ x : B, ∃! t : Γ(J.blowup, Ω),
      ∀ p : DenIdx, J.blowup.presheaf.map (Opens.leSupr Uden p).op t = tChart p x := by
    intro x
    refine J.blowup.sheaf.existsUnique_gluing' Uden Ω (fun p ↦ Opens.leSupr Uden p) le_rfl
      (fun p ↦ tChart p x) ?_
    intro p₁ p₂
    change J.blowup.presheaf.map (homOfLE inf_le_left).op (tChart p₁ x) =
      J.blowup.presheaf.map (homOfLE inf_le_right).op (tChart p₂ x)
    by_cases hne : Nonempty (Uden p₁ ⊓ Uden p₂ : J.blowup.Opens)
    · have ⟨⟨z, hz⟩⟩ := hne
      have h1 : Nonempty (Uden p₁) := ⟨⟨z, hz.1⟩⟩
      have h2 : Nonempty (Uden p₂) := ⟨⟨z, hz.2⟩⟩
      apply J.blowup.germToFunctionField_injective (Uden p₁ ⊓ Uden p₂)
      rw [germToFunctionField_res inf_le_left, germToFunctionField_res inf_le_right,
        htChart p₁ x h1, htChart p₂ x h2]
    · have hbot : (Uden p₁ ⊓ Uden p₂ : J.blowup.Opens) = ⊥ := by
        ext z
        exact ⟨fun hz ↦ (hne ⟨⟨z, hz⟩⟩).elim, False.elim⟩
      have hsub : Subsingleton Γ(J.blowup, Uden p₁ ⊓ Uden p₂) := by
        rw [hbot]
        infer_instance
      exact Subsingleton.elim _ _
  choose φFun hφRes _ using hglue
  have hφGerm : ∀ x : B,
      J.blowup.germToFunctionField Ω (φFun x) = J.blowupToBase.functionFieldMap (ψ.hom x) := by
    intro x
    obtain ⟨⟨z, hz⟩⟩ := hΩne
    obtain ⟨p, hzp⟩ := Opens.mem_iSup.mp hz
    have hp : Nonempty (Uden p) := ⟨⟨z, hzp⟩⟩
    have hres := germToFunctionField_res (Opens.leSupr Uden p).le (φFun x)
    rw [← hres]
    exact (congrArg (J.blowup.germToFunctionField (Uden p)) (hφRes x p)).trans (htChart p x hp)
  let φ : B →+* Γ(J.blowup, Ω) :=
    { toFun := φFun
      map_one' := J.blowup.germToFunctionField_injective Ω (by simp [hφGerm])
      map_mul' := fun x y ↦ J.blowup.germToFunctionField_injective Ω (by simp [hφGerm, map_mul])
      map_zero' := J.blowup.germToFunctionField_injective Ω (by simp [hφGerm])
      map_add' := fun x y ↦
        J.blowup.germToFunctionField_injective Ω (by simp [hφGerm, map_add]) }
  let g : Ω.toScheme ⟶ Spec (.of B) :=
    (ΓSpec.adjunction.homEquiv Ω.toScheme (op (.of B)))
      ((CommRingCat.ofHom φ ≫ Ω.topIso.inv).op)
  have hg_app : (Scheme.ΓSpecIso (.of B)).inv ≫ g.appTop ≫ Ω.topIso.hom =
      CommRingCat.ofHom φ := by
    dsimp only [g]
    rw [← Category.assoc, ΓSpecIso_inv_ΓSpec_adjunction_homEquiv, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have hg_germ : (Scheme.ΓSpecIso (.of B)).inv ≫ g.appTop ≫ Ω.topIso.hom ≫
      J.blowup.germToFunctionField Ω = ψ ≫ J.blowupToBase.functionFieldMap := by
    calc (Scheme.ΓSpecIso (.of B)).inv ≫ g.appTop ≫ Ω.topIso.hom ≫
          J.blowup.germToFunctionField Ω
        = ((Scheme.ΓSpecIso (.of B)).inv ≫ g.appTop ≫ Ω.topIso.hom) ≫
            J.blowup.germToFunctionField Ω := by simp only [Category.assoc]
      _ = CommRingCat.ofHom φ ≫ J.blowup.germToFunctionField Ω := by rw [hg_app]
      _ = ψ ≫ J.blowupToBase.functionFieldMap := by
          ext x
          exact hφGerm x
  have hg_over : g ≫ Spec.map (CommRingCat.ofHom (algebraMap R₀ B)) =
      Ω.ι ≫ J.blowupToBase ≫ fP :=
    comp_specMap_eq_of_germ fP ψ Ω hψ g hg_germ
  -- Step 3: Prove `g` is proper by showing the graph `γ : Ω ⟶ Spec B ×_{Spec R₀} Bl_J(P)`
  -- is a closed immersion.
  let fB : Spec (.of B) ⟶ Spec (.of R₀) := Spec.map (CommRingCat.ofHom (algebraMap R₀ B))
  let Z : Scheme.{u} := pullback fB (J.blowupToBase ≫ fP)
  let p₁ : Z ⟶ Spec (.of B) := pullback.fst fB (J.blowupToBase ≫ fP)
  let p₂ : Z ⟶ J.blowup := pullback.snd fB (J.blowupToBase ≫ fP)
  let γ : Ω.toScheme ⟶ Z := pullback.lift g Ω.ι hg_over
  have hγp₁ : γ ≫ p₁ = g := pullback.lift_fst g Ω.ι hg_over
  have hγp₂ : γ ≫ p₂ = Ω.ι := pullback.lift_snd g Ω.ι hg_over
  have _ : IsAffineHom fB := inferInstance
  have _ : IsAffineHom p₂ :=
    isAffineHom_isStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback fB (J.blowupToBase ≫ fP)) inferInstance
  have _ : IsProper (J.blowupToBase ≫ fP) := inferInstance
  have _ : IsProper p₁ := inferInstance
  have hγ_closed : IsClosedImmersion γ := by
    let GenIdx := Σ U : P.affineOpens,
      { d : Γ(P, U.1) // d ∈ denomIdealAt P s U ∨ ∃ b : s, d ∈ numIdealAt P s b.1 U }
    have hd_mem : ∀ k : GenIdx, k.2.1 ∈ J.ideal k.1 := fun k ↦ by
      rcases k.2.2 with hd | ⟨b, hd⟩
      · exact denomIdeal_le_clearingIdeal P s k.1 hd
      · exact numIdeal_le_clearingIdeal P s b k.1 hd
    let Vcov : GenIdx → J.blowup.Opens := fun k ↦
      (clearingChart k.1 (hd_mem k)).opensRange
    have hVcov_aff : ∀ k : GenIdx, IsAffineOpen (Vcov k) :=
      fun k ↦ isAffineOpen_opensRange (clearingChart k.1 (hd_mem k))
    let Wcov : GenIdx → Z.affineOpens :=
      fun k ↦ ⟨p₂ ⁻¹ᵁ Vcov k, (hVcov_aff k).preimage p₂⟩
    have hWcov_top : ⨆ k : GenIdx, (Wcov k : Z.Opens) = ⊤ := by
      have hVtop : ⨆ k : GenIdx, Vcov k = ⊤ := by
        rw [eq_top_iff]
        intro z _
        obtain ⟨U, hU⟩ := Opens.mem_iSup.mp ((iSup_affineOpens_eq_top P).ge
          (Set.mem_univ (J.blowupToBase z)))
        have hzchart : z ∈ (J.blowupChart (isAffineOpen_val U)).opensRange := by
          rwa [J.opensRange_blowupChart (isAffineOpen_val U)]
        obtain ⟨y, rfl⟩ := hzchart
        let SubU := { d : Γ(P, U.1) //
          d ∈ denomIdealAt P s U ∨ ∃ b : s, d ∈ numIdealAt P s b.1 U }
        have hspan : Ideal.span (Set.range (Subtype.val : SubU → Γ(P, U.1))) = J.ideal U := by
          rw [ideal_clearingIdeal P s U]
          apply le_antisymm
          · rw [Ideal.span_le]
            rintro _ ⟨⟨d, hd⟩, rfl⟩
            rcases hd with h | ⟨b, h⟩
            · exact Ideal.mem_sup_left h
            · exact Ideal.mem_sup_right (Ideal.mem_iSup_of_mem b h)
          · refine sup_le (fun d hd ↦ Ideal.subset_span ⟨⟨d, Or.inl hd⟩, rfl⟩)
              (iSup_le fun b d hd ↦ Ideal.subset_span ⟨⟨d, Or.inr ⟨b, hd⟩⟩, rfl⟩)
        have hcovU :=
          iSup_opensRange_affineBlowupι (s := (Subtype.val : SubU → Γ(P, U.1))) hspan
        obtain ⟨d, hyd⟩ := Opens.mem_iSup.mp (hcovU.ge (Set.mem_univ y))
        refine Opens.mem_iSup.mpr ⟨⟨U, d⟩, ?_⟩
        obtain ⟨w, hw⟩ := hyd
        exact ⟨w, by simp [clearingChart, hw]⟩
      change ⨆ k : GenIdx, p₂ ⁻¹ᵁ Vcov k = ⊤
      rw [← Scheme.Hom.preimage_iSup, hVtop, Scheme.Hom.preimage_top]
    refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion)
      (fun k ↦ (Wcov k).1) hWcov_top fun k ↦ ?_
    rcases k.2.2 with hd | ⟨b, hd⟩
    · exact isClosedImmersion_restrict_of_le_opensRange hγp₂ (hVcov_aff k) (Wcov k).2
        (le_iSup Uden ⟨k.1, ⟨k.2.1, hd⟩⟩)
    · obtain ⟨x₀, _, hx₀⟩ := Finset.mem_image.mp b.2
      exact isClosedImmersion_restrict_of_numIdeal s rfl ψ φ hφGerm g hg_app
        p₁ p₂ γ hγp₁ hγp₂ k.1 (hd_mem k) hd hx₀ (Wcov k).2
        (fun ha ↦ le_iSup Uden ⟨k.1, ⟨_, ha⟩⟩)
  have _ : IsProper γ := inferInstance
  have hg_proper : IsProper g := by
    rw [← hγp₁]
    infer_instance
  -- Step 4: Verify extension property on any nonempty open `W ⊆ P` carrying a compatible `gW`.
  refine ⟨J, hJne, Ω, hΩne, g, inferInstance, inferInstance, hg_proper, hg_over,
    fun _ _ ↦ hg_germ, fun W hW gW hgW ↦ ?_⟩
  have h1_den : ∀ U : P.affineOpens, U.1 ≤ W → (1 : Γ(P, U.1)) ∈ denomIdealAt P s U := by
    intro U hUW
    by_cases hU : Nonempty U.1
    · rw [mem_denomIdealAt_iff P s]
      intro b hb
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb
      refine ⟨P.presheaf.map (homOfLE hUW).op
        (W.topIso.hom (gW.appTop ((Scheme.ΓSpecIso (.of B)).inv x))), ?_⟩
      rw [germToFunctionField_res hUW, map_one, one_mul]
      exact ConcreteCategory.congr_hom hgW x
    · simp [denomIdealAt, hU]
  have hdisj : Disjoint (W : Set P) (J.support : Set P) := by
    refine Set.disjoint_left.mpr fun x hxW hxJ ↦ ?_
    obtain ⟨U, hU, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset hxW
    have h1J : (1 : Γ(P, U)) ∈ J.ideal ⟨U, hU⟩ :=
      denomIdeal_le_clearingIdeal P s ⟨U, hU⟩ (h1_den ⟨U, hU⟩ hUW)
    have hmem := (J.mem_support_iff_of_mem (U := ⟨U, hU⟩) hxU).mp hxJ
    have hnot : x ∉ P.basicOpen (1 : Γ(P, U)) :=
      (P.mem_zeroLocus_iff (J.ideal ⟨U, hU⟩ : Set Γ(P, U)) x).mp hmem 1 h1J
    rw [P.basicOpen_of_isUnit isUnit_one] at hnot
    exact hnot hxU
  have hWΩ : J.blowupToBase ⁻¹ᵁ W ≤ Ω := by
    intro z hz
    have hzW : J.blowupToBase z ∈ W := hz
    obtain ⟨U, hU, hxU, hUW⟩ := exists_isAffineOpen_mem_and_subset hzW
    have h1den : (1 : Γ(P, U)) ∈ denomIdealAt P s ⟨U, hU⟩ := h1_den ⟨U, hU⟩ hUW
    have h1J : (1 : Γ(P, U)) ∈ J.ideal ⟨U, hU⟩ :=
      denomIdeal_le_clearingIdeal P s ⟨U, hU⟩ h1den
    have htop : J.ideal ⟨U, hU⟩ = ⊤ := Ideal.eq_top_of_isUnit_mem _ h1J isUnit_one
    have hchart_top : (affineBlowupι (Localization.Away (1 : Γ(P, U))) h1J).opensRange = ⊤ := by
      have hspan :
          Ideal.span (Set.range fun _ : Unit ↦ (1 : Γ(P, U))) = J.ideal ⟨U, hU⟩ := by
        rw [htop, Set.range_const, Ideal.span_singleton_one]
      have hcov := iSup_opensRange_affineBlowupι (s := fun _ : Unit ↦ (1 : Γ(P, U))) hspan
      simpa using hcov
    have hz_chart : z ∈ (J.blowupChart hU).opensRange := by
      rwa [J.opensRange_blowupChart hU]
    obtain ⟨y, rfl⟩ := hz_chart
    have hy : y ∈ (affineBlowupι (Localization.Away (1 : Γ(P, U))) h1J).opensRange := by
      rw [hchart_top]; trivial
    obtain ⟨w, rfl⟩ := hy
    exact Opens.mem_iSup.mpr ⟨⟨⟨U, hU⟩, ⟨1, h1den⟩⟩, ⟨w, rfl⟩⟩
  refine ⟨hdisj, hWΩ, ?_⟩
  have _ : IsIso (J.blowupToBase ∣_ W) :=
    J.isIso_blowupToBase_restrict_of_disjoint_support hdisj
  have hpre_ne : Nonempty (J.blowupToBase ⁻¹ᵁ W) := by
    obtain ⟨w⟩ := hW
    obtain ⟨z, _⟩ := (J.blowupToBase ∣_ W).surjective w
    exact ⟨z⟩
  refine eq_of_germToFunctionField_appTop (J.blowupToBase ⁻¹ᵁ W) _ _ ?_
  have hLHS : (Scheme.ΓSpecIso (.of B)).inv ≫ (J.blowup.homOfLE hWΩ ≫ g).appTop ≫
      (J.blowupToBase ⁻¹ᵁ W).topIso.hom ≫
      J.blowup.germToFunctionField (J.blowupToBase ⁻¹ᵁ W) =
      ψ ≫ J.blowupToBase.functionFieldMap := by
    have h1 : (J.blowup.homOfLE hWΩ).appTop ≫ (J.blowupToBase ⁻¹ᵁ W).topIso.hom =
        Ω.topIso.hom ≫ J.blowup.presheaf.map (homOfLE hWΩ).op :=
      homOfLE_appTop_topIso_hom hWΩ
    have h2 : J.blowup.presheaf.map (homOfLE hWΩ).op ≫
        J.blowup.germToFunctionField (J.blowupToBase ⁻¹ᵁ W) =
        J.blowup.germToFunctionField Ω := by
      simp [Scheme.germToFunctionField]
    calc (Scheme.ΓSpecIso (.of B)).inv ≫ (J.blowup.homOfLE hWΩ ≫ g).appTop ≫
          (J.blowupToBase ⁻¹ᵁ W).topIso.hom ≫
            J.blowup.germToFunctionField (J.blowupToBase ⁻¹ᵁ W)
        = (Scheme.ΓSpecIso (.of B)).inv ≫ g.appTop ≫
            ((J.blowup.homOfLE hWΩ).appTop ≫ (J.blowupToBase ⁻¹ᵁ W).topIso.hom) ≫
              J.blowup.germToFunctionField (J.blowupToBase ⁻¹ᵁ W) := by
          rw [Scheme.Hom.comp_appTop, Category.assoc, Category.assoc]
      _ = (Scheme.ΓSpecIso (.of B)).inv ≫ g.appTop ≫ Ω.topIso.hom ≫
            J.blowup.germToFunctionField Ω := by rw [h1, Category.assoc, h2]
      _ = ψ ≫ J.blowupToBase.functionFieldMap := hg_germ
  have hRHS : (Scheme.ΓSpecIso (.of B)).inv ≫ ((J.blowupToBase ∣_ W) ≫ gW).appTop ≫
      (J.blowupToBase ⁻¹ᵁ W).topIso.hom ≫
      J.blowup.germToFunctionField (J.blowupToBase ⁻¹ᵁ W) =
      ψ ≫ J.blowupToBase.functionFieldMap := by
    have h1 : (J.blowupToBase ∣_ W).appTop ≫ (J.blowupToBase ⁻¹ᵁ W).topIso.hom =
        W.topIso.hom ≫ J.blowupToBase.app W := by
      have hm : (J.blowupToBase ∣_ W) ≫ W.ι =
          (J.blowupToBase ⁻¹ᵁ W).ι ≫ J.blowupToBase :=
        morphismRestrict_ι J.blowupToBase W
      have htop : (⊤ : (J.blowupToBase ⁻¹ᵁ W).toScheme.Opens) ≤
          ((J.blowupToBase ∣_ W) ≫ W.ι) ⁻¹ᵁ W := by
        rw [hm, Scheme.Hom.comp_preimage]
        exact (Scheme.Opens.ι_preimage_self _).symm.le
      have h2 := appLE_congr hm W ⊤ htop
      have ha := Scheme.Hom.appLE_comp_appLE (J.blowupToBase ∣_ W) W.ι W ⊤ ⊤
        (Scheme.Opens.ι_preimage_self _).symm.le (J.blowupToBase ∣_ W).preimage_top.symm.le
      have hb := Scheme.Hom.appLE_comp_appLE (J.blowupToBase ⁻¹ᵁ W).ι J.blowupToBase
        W (J.blowupToBase ⁻¹ᵁ W) ⊤ le_rfl (Scheme.Opens.ι_preimage_self _).symm.le
      rw [← ha, ← hb] at h2
      rw [ι_appLE_top_eq_topIso_inv, ι_appLE_top_eq_topIso_inv,
        appLE_top_top_eq_appTop, Scheme.Hom.appLE_eq_app] at h2
      calc (J.blowupToBase ∣_ W).appTop ≫ (J.blowupToBase ⁻¹ᵁ W).topIso.hom
          = W.topIso.hom ≫ (W.topIso.inv ≫ (J.blowupToBase ∣_ W).appTop) ≫
              (J.blowupToBase ⁻¹ᵁ W).topIso.hom := by
            rw [← Category.assoc, Iso.hom_inv_id_assoc]
        _ = W.topIso.hom ≫ J.blowupToBase.app W := by
            rw [h2, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    calc (Scheme.ΓSpecIso (.of B)).inv ≫ ((J.blowupToBase ∣_ W) ≫ gW).appTop ≫
          (J.blowupToBase ⁻¹ᵁ W).topIso.hom ≫
            J.blowup.germToFunctionField (J.blowupToBase ⁻¹ᵁ W)
        = (Scheme.ΓSpecIso (.of B)).inv ≫ gW.appTop ≫
            ((J.blowupToBase ∣_ W).appTop ≫ (J.blowupToBase ⁻¹ᵁ W).topIso.hom) ≫
              J.blowup.germToFunctionField (J.blowupToBase ⁻¹ᵁ W) := by
          rw [Scheme.Hom.comp_appTop, Category.assoc, Category.assoc]
      _ = (Scheme.ΓSpecIso (.of B)).inv ≫ gW.appTop ≫ W.topIso.hom ≫
            (J.blowupToBase.app W ≫
              J.blowup.germToFunctionField (J.blowupToBase ⁻¹ᵁ W)) := by
          rw [h1, Category.assoc]
      _ = ((Scheme.ΓSpecIso (.of B)).inv ≫ gW.appTop ≫ W.topIso.hom ≫
            P.germToFunctionField W) ≫ J.blowupToBase.functionFieldMap := by
          rw [← Scheme.Hom.germToFunctionField_functionFieldMap J.blowupToBase W]
          simp only [Category.assoc]
      _ = ψ ≫ J.blowupToBase.functionFieldMap := by rw [hgW]
  exact hLHS.trans hRHS.symm

end ProperToSpec

end AlgebraicGeometry

end
