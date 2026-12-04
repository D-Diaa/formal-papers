module

public import PaperLib.Geometry.GeneralizedPolygon.RankTwoSplit

import PaperLib.FieldTheory.Finite.SubfieldLattice
import PaperLib.Geometry.GeneralizedPolygon.TwistedTrialityRoots
import PaperLib.Geometry.GeneralizedPolygon.TwistedTrialityWeyl
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.Algebra.CharP.Frobenius.Fixed
import TauCeti.Algebra.Lie.D4.Tripled.Frobenius
import TauCeti.Algebra.Lie.D4.Tripled.Generated.Positive.BorelCandidate
import TauCeti.Algebra.Lie.D4.Tripled.MaximalTorus
import TauCeti.Algebra.Lie.D4.Tripled.Triality.Basic

/-!
# Tits's Twisted Triality Generalized Hexagons

Constructs Tits's classical finite thick generalized `6`-gons `T(q, q ^ 3)` of polygon order
`(q, q ^ 3)` for every prime power `q` via Steinberg's twisted triality group `³D₄(q)` inside
`TauCeti.D4Tripled.points (GaloisField p (3 * k))` and
`Configuration.exists_isGeneralizedPolygon_of_rankTwoSplit`.

## Main declarations

- `Configuration.exists_twistedTrialityHexagon`: for every prime power `q`, there exist finite
  types `P` and `L` with `[Membership P L]` forming a thick generalized `6`-gon of polygon order
  `(q, q ^ 3)`.
-/

public section

namespace Configuration

open TauCeti TauCeti.D4Tripled
open Matrix Matrix.GeneralLinearGroup
open scoped Pointwise

section SemidirectHelper

private def semidirectSubgroup {G : Type*} [Group G] (R N : Subgroup G)
    (hnorm : ∀ r ∈ R, ∀ n ∈ N, r * n * r⁻¹ ∈ N) : Subgroup G where
  carrier := (R : Set G) * (N : Set G)
  one_mem' := ⟨1, R.one_mem, 1, N.one_mem, mul_one 1⟩
  mul_mem' := by
    rintro _ _ ⟨r₁, hr₁, n₁, hn₁, rfl⟩ ⟨r₂, hr₂, n₂, hn₂, rfl⟩
    refine ⟨r₁ * r₂, R.mul_mem hr₁ hr₂, r₂⁻¹ * n₁ * r₂ * n₂, N.mul_mem ?_ hn₂, ?_⟩
    · simpa only [inv_inv] using hnorm r₂⁻¹ (R.inv_mem hr₂) n₁ hn₁
    · group
  inv_mem' := by
    rintro _ ⟨r, hr, n, hn, rfl⟩
    refine ⟨r⁻¹, R.inv_mem hr, r * n⁻¹ * r⁻¹, hnorm r hr n⁻¹ (N.inv_mem hn), ?_⟩
    group

private lemma semidirectSubgroup_eq_sup {G : Type*} [Group G] (R N : Subgroup G)
    (hnorm : ∀ r ∈ R, ∀ n ∈ N, r * n * r⁻¹ ∈ N) :
    semidirectSubgroup R N hnorm = R ⊔ N := by
  apply le_antisymm
  · rintro _ ⟨r, hr, n, hn, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hr) (Subgroup.mem_sup_right hn)
  · refine sup_le (fun r hr ↦ ⟨r, hr, 1, N.one_mem, mul_one r⟩)
      (fun n hn ↦ ⟨1, R.one_mem, n, hn, one_mul n⟩)

private lemma sup_set_mul_eq {G : Type*} [Group G] (R N : Subgroup G)
    (hnorm : ∀ r ∈ R, ∀ n ∈ N, r * n * r⁻¹ ∈ N) :
    ((R ⊔ N : Subgroup G) : Set G) = (R : Set G) * (N : Set G) := by
  rw [← semidirectSubgroup_eq_sup R N hnorm]
  rfl

private lemma sup_set_mul_eq_comm {G : Type*} [Group G] (R N : Subgroup G)
    (hnorm : ∀ r ∈ R, ∀ n ∈ N, r * n * r⁻¹ ∈ N) :
    ((R ⊔ N : Subgroup G) : Set G) = (N : Set G) * (R : Set G) := by
  rw [sup_set_mul_eq R N hnorm]
  ext x
  constructor
  · rintro ⟨r, hr, n, hn, rfl⟩
    exact ⟨r * n * r⁻¹, hnorm r hr n hn, r, hr, by group⟩
  · rintro ⟨n, hn, r, hr, rfl⟩
    refine ⟨r, hr, r⁻¹ * n * r, ?_, by group⟩
    have h := hnorm r⁻¹ (R.inv_mem hr) n hn
    rwa [inv_inv] at h

end SemidirectHelper

section TwistedTrialityData

private lemma mem_coe_field_iff {p k : ℕ} [Fact p.Prime] (x : GaloisField p (3 * k)) :
    x ∈ IntermediateField.frobeniusPow (ZMod p) (GaloisField p (3 * k)) k ↔
      iterateFrobenius (GaloisField p (3 * k)) p k x = x := by
  rw [IntermediateField.mem_frobeniusPow, Nat.card_zmod, iterateFrobenius_def]

private lemma frobenius_three_eq {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    (x : GaloisField p (3 * k)) :
    iterateFrobenius (GaloisField p (3 * k)) p k
        (iterateFrobenius (GaloisField p (3 * k)) p k
          (iterateFrobenius (GaloisField p (3 * k)) p k x)) = x := by
  let _ : Fintype (GaloisField p (3 * k)) := Fintype.ofFinite _
  have h3k : k + k + k = 3 * k := by omega
  have hcard : Fintype.card (GaloisField p (3 * k)) = p ^ (3 * k) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (3 * k) (by omega)]
  rw [← iterateFrobenius_add_apply, ← iterateFrobenius_add_apply, h3k, iterateFrobenius_def,
    ← hcard]
  exact FiniteField.pow_card x

private noncomputable def frRingHom (p k : ℕ) [Fact p.Prime] :
    GaloisField p (3 * k) →+* GaloisField p (3 * k) :=
  iterateFrobenius (GaloisField p (3 * k)) p k

private lemma frRingHom_three_eq {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    (x : GaloisField p (3 * k)) :
    frRingHom p k (frRingHom p k (frRingHom p k x)) = x :=
  frobenius_three_eq hk x

private lemma frobenius_symm_add_mem {p k : ℕ} [Fact p.Prime]
    (x₀ x₁ x₂ : GaloisField p (3 * k))
    (h01 : frRingHom p k x₀ = x₁) (h12 : frRingHom p k x₁ = x₂)
    (h20 : frRingHom p k x₂ = x₀) :
    x₀ + x₁ + x₂ ∈ IntermediateField.frobeniusPow (ZMod p) (GaloisField p (3 * k)) k := by
  rw [mem_coe_field_iff]
  change frRingHom p k (x₀ + x₁ + x₂) = x₀ + x₁ + x₂
  rw [map_add, map_add, h01, h12, h20]
  abel

private noncomputable abbrev BaseField (p k : ℕ) [Fact p.Prime] :=
  IntermediateField.frobeniusPow (ZMod p) (GaloisField p (3 * k)) k

private noncomputable def steinbergEnd (p k : ℕ) [Fact p.Prime] :
    points (GaloisField p (3 * k)) →* points (GaloisField p (3 * k)) :=
  (trialityPoints (GaloisField p (3 * k))).toMonoidHom.comp
    (TauCeti.D4Tripled.frobenius p k (GaloisField p (3 * k)))

private noncomputable def twX₀ (p k : ℕ) [Fact p.Prime] :
    Multiplicative (GaloisField p (3 * k)) →* points (GaloisField p (3 * k)) where
  toFun t :=
    let t₀ := Multiplicative.toAdd t
    d4TripleRoot₀ (GaloisField p (3 * k)) t₀ (frRingHom p k t₀) (frRingHom p k (frRingHom p k t₀))
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, map_add, d4TripleRoot₀_add]

private noncomputable def twX₂ (p k : ℕ) [Fact p.Prime] :
    Multiplicative (BaseField p k) →* points (GaloisField p (3 * k)) where
  toFun u := d4RootX₂ (GaloisField p (3 * k)) ((Multiplicative.toAdd u : BaseField p k) :
    GaloisField p (3 * k))
  map_one' := by simp
  map_mul' a b := by
    simp only [toAdd_mul, IntermediateField.coe_add, d4RootX₂_add]

private noncomputable def twX₃ (p k : ℕ) [Fact p.Prime] :
    Multiplicative (GaloisField p (3 * k)) →* points (GaloisField p (3 * k)) :=
  ((MulAut.conj (d4TrialityWeylShort (GaloisField p (3 * k)))⁻¹).toMonoidHom).comp (twX₀ p k)

private noncomputable def twX₄ (p k : ℕ) [Fact p.Prime] :
    Multiplicative (GaloisField p (3 * k)) →* points (GaloisField p (3 * k)) :=
  ((MulAut.conj (d4TrialityWeylLong (GaloisField p (3 * k)))⁻¹).toMonoidHom).comp (twX₃ p k)

private noncomputable def twX₅ (p k : ℕ) [Fact p.Prime] :
    Multiplicative (BaseField p k) →* points (GaloisField p (3 * k)) :=
  ((MulAut.conj (d4TrialityWeylLong (GaloisField p (3 * k)))⁻¹).toMonoidHom).comp (twX₂ p k)

private noncomputable def twX₆ (p k : ℕ) [Fact p.Prime] :
    Multiplicative (BaseField p k) →* points (GaloisField p (3 * k)) :=
  ((MulAut.conj (d4TrialityWeylShort (GaloisField p (3 * k)))⁻¹).toMonoidHom).comp (twX₅ p k)

private lemma twX₀_apply {p k : ℕ} [Fact p.Prime] (t : GaloisField p (3 * k)) :
    twX₀ p k (Multiplicative.ofAdd t) =
      d4TripleRoot₀ (GaloisField p (3 * k)) t (frRingHom p k t)
        (frRingHom p k (frRingHom p k t)) :=
  rfl

private lemma twX₂_apply {p k : ℕ} [Fact p.Prime] (u : BaseField p k) :
    twX₂ p k (Multiplicative.ofAdd u) =
      d4RootX₂ (GaloisField p (3 * k)) (u : GaloisField p (3 * k)) :=
  rfl

private lemma twX₃_apply {p k : ℕ} [Fact p.Prime] (t : GaloisField p (3 * k)) :
    twX₃ p k (Multiplicative.ofAdd t) =
      d4TripleRoot₃ (GaloisField p (3 * k)) t (frRingHom p k t)
        (frRingHom p k (frRingHom p k t)) := by
  simp only [twX₃, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
    d4TripleRoot₃_def, twX₀_apply]

private lemma twX₄_apply {p k : ℕ} [Fact p.Prime] (t : GaloisField p (3 * k)) :
    twX₄ p k (Multiplicative.ofAdd t) =
      d4TripleRoot₄ (GaloisField p (3 * k)) t (frRingHom p k t)
        (frRingHom p k (frRingHom p k t)) := by
  simp only [twX₄, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
    d4TripleRoot₄_def, twX₃_apply]

private lemma twX₅_apply {p k : ℕ} [Fact p.Prime] (u : BaseField p k) :
    twX₅ p k (Multiplicative.ofAdd u) =
      d4RootX₅ (GaloisField p (3 * k)) (u : GaloisField p (3 * k)) := by
  simp only [twX₅, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
    d4RootX₅_def, twX₂_apply]

private lemma twX₆_apply {p k : ℕ} [Fact p.Prime] (u : BaseField p k) :
    twX₆ p k (Multiplicative.ofAdd u) =
      d4RootX₆ (GaloisField p (3 * k)) (u : GaloisField p (3 * k)) := by
  simp only [twX₆, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv,
    d4RootX₆_def, twX₅_apply]

private lemma steinbergEnd_weylLong {p k : ℕ} [Fact p.Prime] :
    steinbergEnd p k (d4TrialityWeylLong (GaloisField p (3 * k))) =
      d4TrialityWeylLong (GaloisField p (3 * k)) := by
  rw [steinbergEnd, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    TauCeti.D4Tripled.frobenius_eq_map]
  erw [map_d4TrialityWeylLong]
  exact trialityPoints_d4TrialityWeylLong _

private lemma steinbergEnd_weylShort {p k : ℕ} [Fact p.Prime] :
    steinbergEnd p k (d4TrialityWeylShort (GaloisField p (3 * k))) =
      d4TrialityWeylShort (GaloisField p (3 * k)) := by
  rw [steinbergEnd, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    TauCeti.D4Tripled.frobenius_eq_map]
  erw [map_d4TrialityWeylShort]
  exact trialityPoints_d4TrialityWeylShort _

private lemma steinbergEnd_twX₀ {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    (t : Multiplicative (GaloisField p (3 * k))) :
    steinbergEnd p k (twX₀ p k t) = twX₀ p k t := by
  induction t using Multiplicative.rec with | ofAdd t =>
  rw [twX₀_apply, steinbergEnd, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    TauCeti.D4Tripled.frobenius_eq_map]
  erw [map_d4TripleRoot₀]
  rw [trialityPoints_d4TripleRoot₀]
  change d4TripleRoot₀ _ (frRingHom p k (frRingHom p k (frRingHom p k t)))
    (frRingHom p k t) (frRingHom p k (frRingHom p k t)) = _
  rw [frRingHom_three_eq hk t]

private lemma steinbergEnd_twX₂ {p k : ℕ} [Fact p.Prime] (u : Multiplicative (BaseField p k)) :
    steinbergEnd p k (twX₂ p k u) = twX₂ p k u := by
  induction u using Multiplicative.rec with | ofAdd u =>
  rw [twX₂_apply, steinbergEnd, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    TauCeti.D4Tripled.frobenius_eq_map]
  erw [map_d4RootX₂]
  rw [trialityPoints_d4RootX₂]
  have hu : iterateFrobenius (GaloisField p (3 * k)) p k (u : GaloisField p (3 * k)) = u :=
    (mem_coe_field_iff u.1).mp u.2
  rw [hu]

private lemma twX₀_injective {p k : ℕ} [Fact p.Prime] : Function.Injective (twX₀ p k) := by
  intro a b h
  induction a using Multiplicative.rec with | ofAdd a =>
  induction b using Multiplicative.rec with | ofAdd b =>
  have hinj := (d4TripleRoot₀_injective h).1
  simpa using hinj

private lemma twX₂_injective {p k : ℕ} [Fact p.Prime] : Function.Injective (twX₂ p k) := by
  intro a b h
  induction a using Multiplicative.rec with | ofAdd a =>
  induction b using Multiplicative.rec with | ofAdd b =>
  have hinj : (a : GaloisField p (3 * k)) = (b : GaloisField p (3 * k)) :=
    d4RootX₂_injective h
  exact congrArg Multiplicative.ofAdd (Subtype.ext hinj)

private lemma conj_inv_comm {G : Type*} [Group G] (g a b a' b' : G)
    (ha : g⁻¹ * a * g = a') (hb : g⁻¹ * b * g = b') (hab : a * b = b * a) :
    a' * b' = b' * a' := by
  rw [← ha, ← hb]
  calc (g⁻¹ * a * g) * (g⁻¹ * b * g)
      = g⁻¹ * (a * b) * g := by group
    _ = g⁻¹ * (b * a) * g := by rw [hab]
    _ = (g⁻¹ * b * g) * (g⁻¹ * a * g) := by group

private lemma twX₅_comm_twX₆ {p k : ℕ} [Fact p.Prime] (u v : BaseField p k) :
    twX₅ p k (Multiplicative.ofAdd u) * twX₆ p k (Multiplicative.ofAdd v) =
      twX₆ p k (Multiplicative.ofAdd v) * twX₅ p k (Multiplicative.ofAdd u) := by
  let L := GaloisField p (3 * k)
  rw [twX₅_apply, twX₆_apply]
  exact conj_inv_comm (d4TrialityWeylLong L) _ _ _ _ (d4RootX₅_def L u).symm
    (d4TrialityWeylLong_inv_conj_d4RootX₆ L v) (d4RootX₂_comm_d4RootX₆ L (u : L) (v : L))

private lemma twX₃_comm_twX₆ {p k : ℕ} [Fact p.Prime] (t : GaloisField p (3 * k))
    (v : BaseField p k) :
    twX₃ p k (Multiplicative.ofAdd t) * twX₆ p k (Multiplicative.ofAdd v) =
      twX₆ p k (Multiplicative.ofAdd v) * twX₃ p k (Multiplicative.ofAdd t) := by
  let L := GaloisField p (3 * k)
  rw [twX₃_apply, twX₆_apply]
  exact conj_inv_comm (d4TrialityWeylShort L) _ _ _ _ (d4TripleRoot₃_def L _ _ _).symm
    (d4RootX₆_def L v).symm (d4TripleRoot₀_comm_d4RootX₅ L t _ _ (v : L))

private lemma twX₃_comm_twX₅ {p k : ℕ} [Fact p.Prime] (t : GaloisField p (3 * k))
    (v : BaseField p k) :
    twX₃ p k (Multiplicative.ofAdd t) * twX₅ p k (Multiplicative.ofAdd v) =
      twX₅ p k (Multiplicative.ofAdd v) * twX₃ p k (Multiplicative.ofAdd t) := by
  let L := GaloisField p (3 * k)
  rw [twX₃_apply, twX₅_apply]
  have h5 : (d4TrialityWeylShort L)⁻¹ * d4RootX₆ L (-(v : L)) * d4TrialityWeylShort L =
      d4RootX₅ L v := by
    rw [d4TrialityWeylShort_inv_conj_d4RootX₆, neg_neg]
  exact conj_inv_comm (d4TrialityWeylShort L) _ _ _ _ (d4TripleRoot₃_def L _ _ _).symm
    h5 (d4TripleRoot₀_comm_d4RootX₆ L t _ _ (-(v : L)))

private lemma twX₄_comm_twX₆ {p k : ℕ} [Fact p.Prime] (t : GaloisField p (3 * k))
    (v : BaseField p k) :
    twX₄ p k (Multiplicative.ofAdd t) * twX₆ p k (Multiplicative.ofAdd v) =
      twX₆ p k (Multiplicative.ofAdd v) * twX₄ p k (Multiplicative.ofAdd t) := by
  let L := GaloisField p (3 * k)
  have h := twX₃_comm_twX₆ t v
  rw [twX₃_apply, twX₆_apply] at h
  rw [twX₄_apply, twX₆_apply]
  exact conj_inv_comm (d4TrialityWeylLong L) _ _ _ _ (d4TripleRoot₄_def L _ _ _).symm
    (d4TrialityWeylLong_inv_conj_d4RootX₆ L v) h

private lemma twX₄_comm_twX₅ {p k : ℕ} [Fact p.Prime] (t : GaloisField p (3 * k))
    (v : BaseField p k) :
    twX₄ p k (Multiplicative.ofAdd t) * twX₅ p k (Multiplicative.ofAdd v) =
      twX₅ p k (Multiplicative.ofAdd v) * twX₄ p k (Multiplicative.ofAdd t) := by
  let L := GaloisField p (3 * k)
  rw [twX₄_apply, twX₅_apply]
  exact conj_inv_comm (d4TrialityWeylLong L) _ _ _ _ (d4TripleRoot₄_def L _ _ _).symm
    (d4RootX₅_def L v).symm (d4RootX₂_comm_d4TripleRoot₃ L (v : L) t _ _).symm

private lemma twX₃_mul_twX₄_mul_neg {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    (t s : GaloisField p (3 * k)) :
    ∃ w : BaseField p k,
      twX₃ p k (Multiplicative.ofAdd t) * twX₄ p k (Multiplicative.ofAdd s) *
          twX₃ p k (Multiplicative.ofAdd (-t)) =
        twX₄ p k (Multiplicative.ofAdd s) * twX₆ p k (Multiplicative.ofAdd w) := by
  let L := GaloisField p (3 * k)
  let n₂ := d4TrialityWeylShort L
  let f := frRingHom p k
  have hmem : -(t * s + f t * f s + f (f t) * f (f s)) ∈ BaseField p k := by
    refine neg_mem (frobenius_symm_add_mem (t * s) (f t * f s) (f (f t) * f (f s)) ?_ ?_ ?_)
    · rw [map_mul]
    · rw [map_mul]
    · rw [map_mul]; exact congrArg₂ (· * ·) (frRingHom_three_eq hk t) (frRingHom_three_eq hk s)
  refine ⟨⟨_, hmem⟩, ?_⟩
  have h := d4TripleRoot₀_mul_d4TripleRoot₄_mul_neg L t (f t) (f (f t)) s (f s) (f (f s))
  have hconj := congrArg (fun g ↦ n₂⁻¹ * g * n₂) h
  have hneg : d4TripleRoot₀ L (-t) (-f t) (-f (f t)) =
      d4TripleRoot₀ L (-t) (f (-t)) (f (f (-t))) := by
    simp only [map_neg]
  rw [hneg] at hconj
  rw [twX₃_apply, twX₃_apply, twX₄_apply, twX₆_apply]
  have hlhs : n₂⁻¹ * (d4TripleRoot₀ L t (f t) (f (f t)) * d4TripleRoot₄ L s (f s) (f (f s)) *
        d4TripleRoot₀ L (-t) (f (-t)) (f (f (-t)))) * n₂ =
      d4TripleRoot₃ L t (f t) (f (f t)) * d4TripleRoot₄ L s (f s) (f (f s)) *
        d4TripleRoot₃ L (-t) (f (-t)) (f (f (-t))) := by
    calc n₂⁻¹ * (d4TripleRoot₀ L t (f t) (f (f t)) * d4TripleRoot₄ L s (f s) (f (f s)) *
          d4TripleRoot₀ L (-t) (f (-t)) (f (f (-t)))) * n₂
        = (n₂⁻¹ * d4TripleRoot₀ L t (f t) (f (f t)) * n₂) *
            (n₂⁻¹ * d4TripleRoot₄ L s (f s) (f (f s)) * n₂) *
            (n₂⁻¹ * d4TripleRoot₀ L (-t) (f (-t)) (f (f (-t))) * n₂) := by group
      _ = _ := by rw [← d4TripleRoot₃_def, ← d4TripleRoot₃_def,
          d4TrialityWeylShort_inv_conj_d4TripleRoot₄]
  have hrhs : n₂⁻¹ * (d4TripleRoot₄ L s (f s) (f (f s)) *
        d4RootX₅ L (-(t * s + f t * f s + f (f t) * f (f s)))) * n₂ =
      d4TripleRoot₄ L s (f s) (f (f s)) * d4RootX₆ L ((⟨_, hmem⟩ : BaseField p k) : L) := by
    calc n₂⁻¹ * (d4TripleRoot₄ L s (f s) (f (f s)) *
          d4RootX₅ L (-(t * s + f t * f s + f (f t) * f (f s)))) * n₂
        = (n₂⁻¹ * d4TripleRoot₄ L s (f s) (f (f s)) * n₂) *
            (n₂⁻¹ * d4RootX₅ L (-(t * s + f t * f s + f (f t) * f (f s))) * n₂) := by group
      _ = _ := by rw [d4TrialityWeylShort_inv_conj_d4TripleRoot₄, ← d4RootX₆_def]
  exact hlhs.symm.trans (hconj.trans hrhs)

private lemma twX₀_mul_twX₄_mul_neg {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    (t s : GaloisField p (3 * k)) :
    ∃ w : BaseField p k,
      twX₀ p k (Multiplicative.ofAdd t) * twX₄ p k (Multiplicative.ofAdd s) *
          twX₀ p k (Multiplicative.ofAdd (-t)) =
        twX₄ p k (Multiplicative.ofAdd s) * twX₅ p k (Multiplicative.ofAdd w) := by
  let L := GaloisField p (3 * k)
  let f := frRingHom p k
  have hmem : -(t * s + f t * f s + f (f t) * f (f s)) ∈ BaseField p k := by
    refine neg_mem (frobenius_symm_add_mem (t * s) (f t * f s) (f (f t) * f (f s)) ?_ ?_ ?_)
    · rw [map_mul]
    · rw [map_mul]
    · rw [map_mul]; exact congrArg₂ (· * ·) (frRingHom_three_eq hk t) (frRingHom_three_eq hk s)
  refine ⟨⟨_, hmem⟩, ?_⟩
  have h := d4TripleRoot₀_mul_d4TripleRoot₄_mul_neg L t (f t) (f (f t)) s (f s) (f (f s))
  have hneg : d4TripleRoot₀ L (-t) (-f t) (-f (f t)) =
      d4TripleRoot₀ L (-t) (f (-t)) (f (f (-t))) := by
    simp only [map_neg]
  rw [hneg] at h
  rw [twX₀_apply, twX₀_apply, twX₄_apply, twX₅_apply]
  exact h

private lemma twX₀_mul_twX₃_mul_neg {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    (t s : GaloisField p (3 * k)) :
    ∃ (c₄ : GaloisField p (3 * k)) (c₅ c₆ : BaseField p k),
      twX₀ p k (Multiplicative.ofAdd t) * twX₃ p k (Multiplicative.ofAdd s) *
          twX₀ p k (Multiplicative.ofAdd (-t)) =
        twX₃ p k (Multiplicative.ofAdd s) * twX₄ p k (Multiplicative.ofAdd c₄) *
          twX₅ p k (Multiplicative.ofAdd c₅) * twX₆ p k (Multiplicative.ofAdd c₆) := by
  let L := GaloisField p (3 * k)
  let f := frRingHom p k
  let c₄ := f t * f (f s) + f (f t) * f s
  have hc₄1 : f c₄ = f (f t) * s + t * f (f s) := by
    simp only [c₄, map_add, map_mul, f, frRingHom_three_eq hk]
  have hc₄2 : f (f c₄) = t * f s + f t * s := by
    rw [hc₄1]
    simp only [map_add, map_mul, f, frRingHom_three_eq hk]
  have hc₅ : -(s * f t * f (f t) + f s * t * f (f t) + f (f s) * t * f t) ∈ BaseField p k := by
    refine neg_mem (frobenius_symm_add_mem _ _ _ ?_ ?_ ?_)
    · simp only [map_mul, f, frRingHom_three_eq hk]; ring
    · simp only [map_mul, f, frRingHom_three_eq hk]; ring
    · simp only [map_mul, f, frRingHom_three_eq hk]
  have hc₆ : s * f s * f (f t) + s * f (f s) * f t + f s * f (f s) * t ∈ BaseField p k := by
    rw [add_assoc, add_comm (s * f (f s) * f t), ← add_assoc]
    refine frobenius_symm_add_mem _ _ _ ?_ ?_ ?_
    · simp only [map_mul, f, frRingHom_three_eq hk]
    · simp only [map_mul, f, frRingHom_three_eq hk]; ring
    · simp only [map_mul, f, frRingHom_three_eq hk]; ring
  refine ⟨c₄, ⟨_, hc₅⟩, ⟨_, hc₆⟩, ?_⟩
  have h := d4TripleRoot₀_mul_d4TripleRoot₃_mul_neg L t (f t) (f (f t)) s (f s) (f (f s))
  have hneg : d4TripleRoot₀ L (-t) (-f t) (-f (f t)) =
      d4TripleRoot₀ L (-t) (f (-t)) (f (f (-t))) := by
    simp only [map_neg]
  rw [hneg, ← hc₄1, ← hc₄2] at h
  rw [twX₀_apply, twX₀_apply, twX₃_apply, twX₄_apply, twX₅_apply, twX₆_apply]
  exact h

private lemma twX₀_mul_twX₂_mul_neg {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    (t : GaloisField p (3 * k)) (u : BaseField p k) :
    ∃ (c₃ c₄ : GaloisField p (3 * k)) (c₅ c₆ : BaseField p k),
      twX₀ p k (Multiplicative.ofAdd t) * twX₂ p k (Multiplicative.ofAdd u) *
          twX₀ p k (Multiplicative.ofAdd (-t)) =
        twX₂ p k (Multiplicative.ofAdd u) * twX₃ p k (Multiplicative.ofAdd c₃) *
          twX₄ p k (Multiplicative.ofAdd c₄) * twX₅ p k (Multiplicative.ofAdd c₅) *
          twX₆ p k (Multiplicative.ofAdd c₆) := by
  let L := GaloisField p (3 * k)
  let f := frRingHom p k
  have hu : f (u : L) = u := (mem_coe_field_iff u.1).mp u.2
  have hc₃1 : f (t * u) = f t * u := by rw [map_mul, hu]
  have hc₃2 : f (f (t * u)) = f (f t) * u := by rw [hc₃1, map_mul, hu]
  let c₄ := f t * f (f t) * u
  have hc₄1 : f c₄ = t * f (f t) * u := by
    simp only [c₄, map_mul, hu, f, frRingHom_three_eq hk]; ring
  have hc₄2 : f (f c₄) = t * f t * u := by
    rw [hc₄1]; simp only [map_mul, hu, f, frRingHom_three_eq hk]; ring
  have hnorm : t * f t * f (f t) ∈ BaseField p k := by
    rw [mem_coe_field_iff]
    change f (t * f t * f (f t)) = t * f t * f (f t)
    simp only [f, map_mul, frRingHom_three_eq hk]
    ring
  let n : BaseField p k := ⟨t * f t * f (f t), hnorm⟩
  refine ⟨t * u, c₄, -(n * u), n * (u * u), ?_⟩
  have h := d4TripleRoot₀_mul_d4RootX₂_mul_neg L t (f t) (f (f t)) (u : L)
  have hneg : d4TripleRoot₀ L (-t) (-f t) (-f (f t)) =
      d4TripleRoot₀ L (-t) (f (-t)) (f (f (-t))) := by
    simp only [map_neg]
  rw [hneg, ← hc₃1, ← hc₃2, ← hc₄1, ← hc₄2] at h
  rw [twX₀_apply, twX₀_apply, twX₂_apply, twX₃_apply, twX₄_apply, twX₅_apply, twX₆_apply]
  simpa only [n, NegMemClass.coe_neg, MulMemClass.coe_mul] using h

end TwistedTrialityData

section HexagonsConstruction

private lemma reindexGL_mem_diagonalTorus_of_mem_range_weightTorusPoints {A : Type*} [CommRing A]
    {g : points A} (hg : g ∈ (weightTorusPoints A).range) :
    Generated.Positive.weightOrderEquiv.reindexGL A (g : GL (Fin 24) A) ∈ diagonalTorus A 24 := by
  rw [mem_diagonalTorus_iff]
  have hdiag := (mem_range_weightTorusPoints_iff_isDiag g).mp hg
  intro i j hij
  rw [Equiv.coe_reindexGL, Matrix.submatrix_apply]
  exact hdiag (Generated.Positive.weightOrderEquiv.symm.injective.ne hij)

private lemma mem_normalizer_of_subgroup_norm {G : Type*} [Group G] {N : Subgroup G}
    {n : G} (hn : n ∈ Subgroup.normalizer N) {x : G} (hx : x ∈ N) : n * x * n⁻¹ ∈ N :=
  (Subgroup.mem_normalizer_iff.mp hn x).mp hx

private lemma conj_sup_mem_of_mem {G : Type*} [Group G] {g : G} {R N T : Subgroup G}
    (hR : ∀ r ∈ R, g * r * g⁻¹ ∈ T) (hN : ∀ n ∈ N, g * n * g⁻¹ ∈ T)
    {x : G} (hx : x ∈ R ⊔ N) : g * x * g⁻¹ ∈ T := by
  have hle : R ⊔ N ≤ Subgroup.comap (MulAut.conj g).toMonoidHom T :=
    sup_le hR hN
  exact hle hx

private lemma mem_Hpts_of_steinberg {p k : ℕ} [Fact p.Prime] {g : points (GaloisField p (3 * k))}
    (ht : g ∈ (weightTorusPoints (GaloisField p (3 * k))).range)
    (hs : steinbergEnd p k g = g) :
    g ∈ (weightTorusPoints (GaloisField p (3 * k))).range ⊓
      MonoidHom.eqLocus (steinbergEnd p k) (MonoidHom.id _) :=
  ⟨ht, hs⟩

private lemma twX₃_eq_conj {p k : ℕ} [Fact p.Prime] (t : Multiplicative (GaloisField p (3 * k))) :
    twX₃ p k t =
      (d4TrialityWeylShort (GaloisField p (3 * k)))⁻¹ * twX₀ p k t *
        d4TrialityWeylShort (GaloisField p (3 * k)) := by
  simp only [twX₃, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]

private lemma twX₄_eq_conj {p k : ℕ} [Fact p.Prime] (t : Multiplicative (GaloisField p (3 * k))) :
    twX₄ p k t =
      (d4TrialityWeylLong (GaloisField p (3 * k)))⁻¹ * twX₃ p k t *
        d4TrialityWeylLong (GaloisField p (3 * k)) := by
  simp only [twX₄, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]

private lemma twX₅_eq_conj {p k : ℕ} [Fact p.Prime] (u : Multiplicative (BaseField p k)) :
    twX₅ p k u =
      (d4TrialityWeylLong (GaloisField p (3 * k)))⁻¹ * twX₂ p k u *
        d4TrialityWeylLong (GaloisField p (3 * k)) := by
  simp only [twX₅, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]

private lemma twX₆_eq_conj {p k : ℕ} [Fact p.Prime] (u : Multiplicative (BaseField p k)) :
    twX₆ p k u =
      (d4TrialityWeylShort (GaloisField p (3 * k)))⁻¹ * twX₅ p k u *
        d4TrialityWeylShort (GaloisField p (3 * k)) := by
  simp only [twX₆, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]

private lemma norm_twX₀_of_steinberg {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    {s : Fin 4 → (GaloisField p (3 * k))ˣ}
    (hs : steinbergEnd p k (weightTorusPoints (GaloisField p (3 * k)) s) =
      weightTorusPoints (GaloisField p (3 * k)) s)
    (t : GaloisField p (3 * k)) :
    ∃ t' : GaloisField p (3 * k),
      twX₀ p k (Multiplicative.ofAdd t') =
        weightTorusPoints (GaloisField p (3 * k)) s * twX₀ p k (Multiplicative.ofAdd t) *
          (weightTorusPoints (GaloisField p (3 * k)) s)⁻¹ := by
  obtain ⟨w₀, w₂, w₃, hconj⟩ := weightTorusPoints_conj_d4TripleRoot₀ (GaloisField p (3 * k)) s
  have h1 : steinbergEnd p k (weightTorusPoints (GaloisField p (3 * k)) s *
        twX₀ p k (Multiplicative.ofAdd 1) *
        (weightTorusPoints (GaloisField p (3 * k)) s)⁻¹) =
      weightTorusPoints (GaloisField p (3 * k)) s * twX₀ p k (Multiplicative.ofAdd 1) *
        (weightTorusPoints (GaloisField p (3 * k)) s)⁻¹ := by
    rw [map_mul, map_mul, map_inv, hs, steinbergEnd_twX₀ hk]
  have h1_rhs := hconj 1 1 1
  rw [mul_one, mul_one, mul_one] at h1_rhs
  have harg : twX₀ p k (Multiplicative.ofAdd 1) =
      d4TripleRoot₀ (GaloisField p (3 * k)) 1 1 1 := by
    rw [twX₀_apply, map_one, map_one]
  have hs0 : steinbergEnd p k (d4TripleRoot₀ (GaloisField p (3 * k)) w₀ w₂ w₃) =
      d4TripleRoot₀ (GaloisField p (3 * k)) w₀ w₂ w₃ := by
    rwa [harg, h1_rhs] at h1
  have hmap : steinbergEnd p k (d4TripleRoot₀ (GaloisField p (3 * k)) w₀ w₂ w₃) =
      d4TripleRoot₀ (GaloisField p (3 * k))
        (frRingHom p k w₃) (frRingHom p k w₀) (frRingHom p k w₂) := by
    rw [steinbergEnd, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      TauCeti.D4Tripled.frobenius_eq_map]
    erw [map_d4TripleRoot₀]
    rw [trialityPoints_d4TripleRoot₀]
    rfl
  obtain ⟨_, hw2, hw3⟩ := d4TripleRoot₀_injective (hs0.symm.trans hmap)
  have hw2' : frRingHom p k w₀ = w₂ := hw2.symm
  have hw3' : frRingHom p k w₂ = w₃ := hw3.symm
  refine ⟨w₀ * t, ?_⟩
  have htw : twX₀ p k (Multiplicative.ofAdd (w₀ * t)) =
      d4TripleRoot₀ (GaloisField p (3 * k)) (w₀ * t) (w₂ * frRingHom p k t)
        (w₃ * frRingHom p k (frRingHom p k t)) := by
    simp only [twX₀_apply, map_mul, hw2', hw3']
  rw [htw]
  exact (hconj t (frRingHom p k t) (frRingHom p k (frRingHom p k t))).symm

private lemma norm_twX₂_of_steinberg {p k : ℕ} [Fact p.Prime]
    {s : Fin 4 → (GaloisField p (3 * k))ˣ}
    (hs : steinbergEnd p k (weightTorusPoints (GaloisField p (3 * k)) s) =
      weightTorusPoints (GaloisField p (3 * k)) s)
    (u : BaseField p k) :
    ∃ u' : BaseField p k,
      twX₂ p k (Multiplicative.ofAdd u') =
        weightTorusPoints (GaloisField p (3 * k)) s * twX₂ p k (Multiplicative.ofAdd u) *
          (weightTorusPoints (GaloisField p (3 * k)) s)⁻¹ := by
  obtain ⟨w, hconj⟩ := weightTorusPoints_conj_d4RootX₂ (GaloisField p (3 * k)) s
  have h1 : steinbergEnd p k (weightTorusPoints (GaloisField p (3 * k)) s *
        d4RootX₂ (GaloisField p (3 * k)) 1 *
        (weightTorusPoints (GaloisField p (3 * k)) s)⁻¹) =
      weightTorusPoints (GaloisField p (3 * k)) s * d4RootX₂ (GaloisField p (3 * k)) 1 *
        (weightTorusPoints (GaloisField p (3 * k)) s)⁻¹ := by
    have h2 := steinbergEnd_twX₂ (Multiplicative.ofAdd (1 : BaseField p k))
    rw [twX₂_apply] at h2
    rw [map_mul, map_mul, map_inv, hs]
    exact congrArg (fun g ↦ weightTorusPoints (GaloisField p (3 * k)) s * g *
      (weightTorusPoints (GaloisField p (3 * k)) s)⁻¹) h2
  have h1_rhs := hconj 1
  rw [mul_one] at h1_rhs
  rw [h1_rhs] at h1
  have hmap : steinbergEnd p k (d4RootX₂ (GaloisField p (3 * k)) w) =
      d4RootX₂ (GaloisField p (3 * k)) (iterateFrobenius (GaloisField p (3 * k)) p k w) := by
    rw [steinbergEnd, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      TauCeti.D4Tripled.frobenius_eq_map]
    erw [map_d4RootX₂]
    exact trialityPoints_d4RootX₂ (GaloisField p (3 * k)) _
  rw [hmap] at h1
  have hw_mem : w ∈ BaseField p k := (mem_coe_field_iff w).mpr (d4RootX₂_injective h1)
  let wK : BaseField p k := ⟨w, hw_mem⟩
  refine ⟨wK * u, ?_⟩
  simp only [twX₂_apply, MulMemClass.coe_mul, wK]
  exact (hconj (u : GaloisField p (3 * k))).symm

private lemma bruhat_twX₀_steinberg {p k : ℕ} [Fact p.Prime] (hk : 0 < k)
    {t : GaloisField p (3 * k)} (ht : t ≠ 0) :
    ∃ tor ∈ (weightTorusPoints (GaloisField p (3 * k))).range ⊓
        MonoidHom.eqLocus (steinbergEnd p k) (MonoidHom.id _),
      d4TrialityWeylLong (GaloisField p (3 * k)) * twX₀ p k (Multiplicative.ofAdd t) *
          (d4TrialityWeylLong (GaloisField p (3 * k)))⁻¹ =
        twX₀ p k (Multiplicative.ofAdd (-t⁻¹)) * tor *
          d4TrialityWeylLong (GaloisField p (3 * k)) * twX₀ p k (Multiplicative.ofAdd (-t⁻¹)) := by
  have ht1 : frRingHom p k t ≠ 0 := (map_ne_zero _).mpr ht
  have ht2 : frRingHom p k (frRingHom p k t) ≠ 0 := (map_ne_zero _).mpr ht1
  let tor := weightTorusPoints (GaloisField p (3 * k))
    (Pi.mulSingle 0 (Units.mk0 t⁻¹ (inv_ne_zero ht)) *
     Pi.mulSingle 2 (Units.mk0 (frRingHom p k t)⁻¹ (inv_ne_zero ht1)) *
     Pi.mulSingle 3 (Units.mk0 (frRingHom p k (frRingHom p k t))⁻¹ (inv_ne_zero ht2)))
  have hbr : d4TrialityWeylLong (GaloisField p (3 * k)) * twX₀ p k (Multiplicative.ofAdd t) *
        (d4TrialityWeylLong (GaloisField p (3 * k)))⁻¹ =
      twX₀ p k (Multiplicative.ofAdd (-t⁻¹)) * tor *
        d4TrialityWeylLong (GaloisField p (3 * k)) *
        twX₀ p k (Multiplicative.ofAdd (-t⁻¹)) := by
    have hraw := d4TrialityWeylLong_bruhat ht ht1 ht2
    have heq : d4TripleRoot₀ (GaloisField p (3 * k)) (-t⁻¹) (-(frRingHom p k t)⁻¹)
        (-(frRingHom p k (frRingHom p k t))⁻¹) = twX₀ p k (Multiplicative.ofAdd (-t⁻¹)) := by
      rw [twX₀_apply]
      simp only [map_neg, map_inv₀]
    rwa [heq] at hraw
  have hσtor : steinbergEnd p k tor = tor := by
    have hσeq := congrArg (steinbergEnd p k) hbr
    rw [map_mul, map_mul, map_inv, steinbergEnd_weylLong, steinbergEnd_twX₀ hk] at hσeq
    rw [map_mul, map_mul, map_mul, steinbergEnd_twX₀ hk, steinbergEnd_weylLong, hbr] at hσeq
    exact mul_left_cancel (mul_right_cancel (mul_right_cancel hσeq.symm))
  exact ⟨tor, ⟨⟨_, rfl⟩, hσtor⟩, hbr⟩

private lemma bruhat_twX₂_steinberg {p k : ℕ} [Fact p.Prime]
    {u : BaseField p k} (hu : (u : GaloisField p (3 * k)) ≠ 0) :
    ∃ tor ∈ (weightTorusPoints (GaloisField p (3 * k))).range ⊓
        MonoidHom.eqLocus (steinbergEnd p k) (MonoidHom.id _),
      d4TrialityWeylShort (GaloisField p (3 * k)) * twX₂ p k (Multiplicative.ofAdd u) *
          (d4TrialityWeylShort (GaloisField p (3 * k)))⁻¹ =
        twX₂ p k (Multiplicative.ofAdd (-u⁻¹)) * tor *
          d4TrialityWeylShort (GaloisField p (3 * k)) *
          twX₂ p k (Multiplicative.ofAdd (-u⁻¹)) := by
  let tor := weightTorusPoints (GaloisField p (3 * k))
    (Pi.mulSingle 1 (Units.mk0 (u : GaloisField p (3 * k))⁻¹ (inv_ne_zero hu)))
  have hbr : d4TrialityWeylShort (GaloisField p (3 * k)) * twX₂ p k (Multiplicative.ofAdd u) *
        (d4TrialityWeylShort (GaloisField p (3 * k)))⁻¹ =
      twX₂ p k (Multiplicative.ofAdd (-u⁻¹)) * tor *
        d4TrialityWeylShort (GaloisField p (3 * k)) *
        twX₂ p k (Multiplicative.ofAdd (-u⁻¹)) := by
    have hu_neg_inv : ((-u⁻¹ : BaseField p k) : GaloisField p (3 * k)) =
        -(u : GaloisField p (3 * k))⁻¹ := rfl
    rw [twX₂_apply, twX₂_apply, hu_neg_inv]
    exact d4TrialityWeylShort_bruhat hu
  have hσtor : steinbergEnd p k tor = tor := by
    have hσeq := congrArg (steinbergEnd p k) hbr
    rw [map_mul, map_mul, map_inv, steinbergEnd_weylShort, steinbergEnd_twX₂] at hσeq
    rw [map_mul, map_mul, map_mul, steinbergEnd_twX₂, steinbergEnd_weylShort, hbr] at hσeq
    exact mul_left_cancel (mul_right_cancel (mul_right_cancel hσeq.symm))
  exact ⟨tor, ⟨⟨_, rfl⟩, hσtor⟩, hbr⟩

private noncomputable abbrev twU₅₆ (p k : ℕ) [Fact p.Prime] :
    Subgroup (points (GaloisField p (3 * k))) :=
  (twX₅ p k).range ⊔ (twX₆ p k).range

private noncomputable abbrev twU₄₅₆ (p k : ℕ) [Fact p.Prime] :
    Subgroup (points (GaloisField p (3 * k))) :=
  (twX₄ p k).range ⊔ twU₅₆ p k

private noncomputable abbrev twU₃₄₅₆ (p k : ℕ) [Fact p.Prime] :
    Subgroup (points (GaloisField p (3 * k))) :=
  (twX₃ p k).range ⊔ twU₄₅₆ p k

private noncomputable abbrev twU₁' (p k : ℕ) [Fact p.Prime] :
    Subgroup (points (GaloisField p (3 * k))) :=
  (twX₂ p k).range ⊔ twU₃₄₅₆ p k

private noncomputable abbrev twU₂' (p k : ℕ) [Fact p.Prime] :
    Subgroup (points (GaloisField p (3 * k))) :=
  twU₃₄₅₆ p k ⊔ (twX₀ p k).range

private noncomputable abbrev twU₀ (p k : ℕ) [Fact p.Prime] :
    Subgroup (points (GaloisField p (3 * k))) :=
  (twX₀ p k).range ⊔ twU₁' p k

private noncomputable def twEmb (p k : ℕ) [Fact p.Prime] :
    points (GaloisField p (3 * k)) →* GL (Fin 24) (GaloisField p (3 * k)) :=
  (Generated.Positive.weightOrderEquiv.reindexGL
    (GaloisField p (3 * k))).toMonoidHom.comp (points (GaloisField p (3 * k))).subtype

private lemma tw_U_upper {p k : ℕ} [Fact p.Prime] :
    (twU₀ p k).map (twEmb p k) ≤
      upperUnitriangularGroup (Fin 24) (GaloisField p (3 * k)) := by
  let U := upperUnitriangularGroup (Fin 24) (GaloisField p (3 * k))
  rw [Subgroup.map_le_iff_le_comap]
  have hm₀ : (twX₀ p k).range ≤ Subgroup.comap (twEmb p k) U := by
    rintro _ ⟨t, rfl⟩
    induction t using Multiplicative.rec with | ofAdd t =>
    rw [Subgroup.mem_comap, twX₀_apply]
    exact d4TripleRoot₀_mem_upperUnitriangularGroup _ _ _
  have hm₂ : (twX₂ p k).range ≤ Subgroup.comap (twEmb p k) U := by
    rintro _ ⟨u, rfl⟩
    induction u using Multiplicative.rec with | ofAdd u =>
    rw [Subgroup.mem_comap, twX₂_apply]
    exact d4RootX₂_mem_upperUnitriangularGroup _
  have hm₃ : (twX₃ p k).range ≤ Subgroup.comap (twEmb p k) U := by
    rintro _ ⟨t, rfl⟩
    induction t using Multiplicative.rec with | ofAdd t =>
    rw [Subgroup.mem_comap, twX₃_apply]
    exact d4TripleRoot₃_mem_upperUnitriangularGroup _ _ _
  have hm₄ : (twX₄ p k).range ≤ Subgroup.comap (twEmb p k) U := by
    rintro _ ⟨t, rfl⟩
    induction t using Multiplicative.rec with | ofAdd t =>
    rw [Subgroup.mem_comap, twX₄_apply]
    exact d4TripleRoot₄_mem_upperUnitriangularGroup _ _ _
  have hm₅ : (twX₅ p k).range ≤ Subgroup.comap (twEmb p k) U := by
    rintro _ ⟨u, rfl⟩
    induction u using Multiplicative.rec with | ofAdd u =>
    rw [Subgroup.mem_comap, twX₅_apply]
    exact d4RootX₅_mem_upperUnitriangularGroup _
  have hm₆ : (twX₆ p k).range ≤ Subgroup.comap (twEmb p k) U := by
    rintro _ ⟨u, rfl⟩
    induction u using Multiplicative.rec with | ofAdd u =>
    rw [Subgroup.mem_comap, twX₆_apply]
    exact d4RootX₆_mem_upperUnitriangularGroup _
  exact sup_le hm₀ (sup_le hm₂ (sup_le hm₃ (sup_le hm₄ (sup_le hm₅ hm₆))))

private lemma tw_norm_tower {p k : ℕ} [Fact p.Prime] (hk : 0 < k) :
    (∀ r ∈ (twX₂ p k).range, ∀ n ∈ twU₃₄₅₆ p k, r * n * r⁻¹ ∈ twU₃₄₅₆ p k) ∧
    (∀ r ∈ (twX₀ p k).range, ∀ n ∈ twU₃₄₅₆ p k, r * n * r⁻¹ ∈ twU₃₄₅₆ p k) ∧
    (∀ r ∈ (twX₀ p k).range, ∀ n ∈ twU₁' p k, r * n * r⁻¹ ∈ twU₁' p k) := by
  have hnorm₅₆ : ∀ r ∈ (twX₅ p k).range, ∀ n ∈ (twX₆ p k).range,
      r * n * r⁻¹ ∈ (twX₆ p k).range := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    induction u using Multiplicative.rec with | ofAdd u =>
    induction v using Multiplicative.rec with | ofAdd v =>
    rw [twX₅_comm_twX₆ u v, mul_assoc, mul_inv_cancel, mul_one]
    exact ⟨Multiplicative.ofAdd v, rfl⟩
  have hnorm₄₅₆ : ∀ r ∈ (twX₄ p k).range, ∀ n ∈ twU₅₆ p k, r * n * r⁻¹ ∈ twU₅₆ p k := by
    rintro _ ⟨t, rfl⟩ n hn
    induction t using Multiplicative.rec with | ofAdd t =>
    refine conj_sup_mem_of_mem (R := (twX₅ p k).range) (N := (twX₆ p k).range)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_) hn
    · rcases hx with ⟨v, rfl⟩
      induction v using Multiplicative.rec with | ofAdd v =>
      rw [twX₄_comm_twX₅ t v, mul_assoc, mul_inv_cancel, mul_one]
      exact Subgroup.mem_sup_left ⟨Multiplicative.ofAdd v, rfl⟩
    · rcases hx with ⟨v, rfl⟩
      induction v using Multiplicative.rec with | ofAdd v =>
      rw [twX₄_comm_twX₆ t v, mul_assoc, mul_inv_cancel, mul_one]
      exact Subgroup.mem_sup_right ⟨Multiplicative.ofAdd v, rfl⟩
  have hnorm₃₄₅₆ : ∀ r ∈ (twX₃ p k).range, ∀ n ∈ twU₄₅₆ p k, r * n * r⁻¹ ∈ twU₄₅₆ p k := by
    rintro _ ⟨t, rfl⟩ n hn
    induction t using Multiplicative.rec with | ofAdd t =>
    refine conj_sup_mem_of_mem (R := (twX₄ p k).range) (N := twU₅₆ p k)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_) hn
    · rcases hx with ⟨s, rfl⟩
      induction s using Multiplicative.rec with | ofAdd s =>
      obtain ⟨w, hw⟩ := twX₃_mul_twX₄_mul_neg hk t s
      have hneg : (twX₃ p k (Multiplicative.ofAdd t))⁻¹ = twX₃ p k (Multiplicative.ofAdd (-t)) := by
        rw [← map_inv, ← ofAdd_neg]
      rw [hneg, hw]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨Multiplicative.ofAdd s, rfl⟩)
        (Subgroup.mem_sup_right (Subgroup.mem_sup_right ⟨Multiplicative.ofAdd w, rfl⟩))
    · refine conj_sup_mem_of_mem (R := (twX₅ p k).range) (N := (twX₆ p k).range)
        (fun x hx ↦ ?_) (fun x hx ↦ ?_) hx
      · rcases hx with ⟨v, rfl⟩
        induction v using Multiplicative.rec with | ofAdd v =>
        rw [twX₃_comm_twX₅ t v, mul_assoc, mul_inv_cancel, mul_one]
        exact Subgroup.mem_sup_right (Subgroup.mem_sup_left ⟨Multiplicative.ofAdd v, rfl⟩)
      · rcases hx with ⟨v, rfl⟩
        induction v using Multiplicative.rec with | ofAdd v =>
        rw [twX₃_comm_twX₆ t v, mul_assoc, mul_inv_cancel, mul_one]
        exact Subgroup.mem_sup_right (Subgroup.mem_sup_right ⟨Multiplicative.ofAdd v, rfl⟩)
  have hnorm₂₃₄₅₆ : ∀ r ∈ (twX₂ p k).range, ∀ n ∈ twU₃₄₅₆ p k, r * n * r⁻¹ ∈ twU₃₄₅₆ p k := by
    rintro _ ⟨u, rfl⟩ n hn
    induction u using Multiplicative.rec with | ofAdd u =>
    refine conj_sup_mem_of_mem (R := (twX₃ p k).range) (N := twU₄₅₆ p k)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_) hn
    · rcases hx with ⟨s, rfl⟩
      induction s using Multiplicative.rec with | ofAdd s =>
      have hc : twX₂ p k (Multiplicative.ofAdd u) * twX₃ p k (Multiplicative.ofAdd s) =
          twX₃ p k (Multiplicative.ofAdd s) * twX₂ p k (Multiplicative.ofAdd u) := by
        rw [twX₂_apply, twX₃_apply]
        exact d4RootX₂_comm_d4TripleRoot₃ (GaloisField p (3 * k)) (u : GaloisField p (3 * k)) s _ _
      rw [hc, mul_assoc, mul_inv_cancel, mul_one]
      exact Subgroup.mem_sup_left ⟨Multiplicative.ofAdd s, rfl⟩
    · refine conj_sup_mem_of_mem (R := (twX₄ p k).range) (N := twU₅₆ p k)
        (fun x hx ↦ ?_) (fun x hx ↦ ?_) hx
      · rcases hx with ⟨s, rfl⟩
        induction s using Multiplicative.rec with | ofAdd s =>
        have hc : twX₂ p k (Multiplicative.ofAdd u) * twX₄ p k (Multiplicative.ofAdd s) =
            twX₄ p k (Multiplicative.ofAdd s) * twX₂ p k (Multiplicative.ofAdd u) := by
          rw [twX₂_apply, twX₄_apply]
          exact d4RootX₂_comm_d4TripleRoot₄ (GaloisField p (3 * k))
            (u : GaloisField p (3 * k)) s _ _
        rw [hc, mul_assoc, mul_inv_cancel, mul_one]
        exact Subgroup.mem_sup_right (Subgroup.mem_sup_left ⟨Multiplicative.ofAdd s, rfl⟩)
      · refine conj_sup_mem_of_mem (R := (twX₅ p k).range) (N := (twX₆ p k).range)
          (fun x hx ↦ ?_) (fun x hx ↦ ?_) hx
        · rcases hx with ⟨v, rfl⟩
          induction v using Multiplicative.rec with | ofAdd v =>
          have hneg : (twX₂ p k (Multiplicative.ofAdd u))⁻¹ =
              twX₂ p k (Multiplicative.ofAdd (-u)) := by
            rw [← map_inv, ← ofAdd_neg]
          have hrel := d4RootX₂_mul_d4RootX₅_mul_neg (GaloisField p (3 * k))
            (u : GaloisField p (3 * k)) (v : GaloisField p (3 * k))
          rw [hneg]
          have hmem : twX₂ p k (Multiplicative.ofAdd u) * twX₅ p k (Multiplicative.ofAdd v) *
              twX₂ p k (Multiplicative.ofAdd (-u)) =
              twX₅ p k (Multiplicative.ofAdd v) * twX₆ p k (Multiplicative.ofAdd (-(u * v))) := by
            rw [twX₂_apply, twX₂_apply, twX₅_apply, twX₆_apply]
            simpa only [NegMemClass.coe_neg, MulMemClass.coe_mul] using hrel
          rw [hmem]
          exact Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mul_mem _
            (Subgroup.mem_sup_left ⟨Multiplicative.ofAdd v, rfl⟩)
            (Subgroup.mem_sup_right ⟨Multiplicative.ofAdd (-(u * v)), rfl⟩)))
        · rcases hx with ⟨v, rfl⟩
          induction v using Multiplicative.rec with | ofAdd v =>
          have hc : twX₂ p k (Multiplicative.ofAdd u) * twX₆ p k (Multiplicative.ofAdd v) =
              twX₆ p k (Multiplicative.ofAdd v) * twX₂ p k (Multiplicative.ofAdd u) := by
            rw [twX₂_apply, twX₆_apply]
            exact d4RootX₂_comm_d4RootX₆ (GaloisField p (3 * k))
              (u : GaloisField p (3 * k)) (v : GaloisField p (3 * k))
          rw [hc, mul_assoc, mul_inv_cancel, mul_one]
          exact Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_sup_right
            ⟨Multiplicative.ofAdd v, rfl⟩))
  have hnorm₁₃₄₅₆ : ∀ r ∈ (twX₀ p k).range, ∀ n ∈ twU₃₄₅₆ p k, r * n * r⁻¹ ∈ twU₃₄₅₆ p k := by
    rintro _ ⟨t, rfl⟩ n hn
    induction t using Multiplicative.rec with | ofAdd t =>
    have hneg : (twX₀ p k (Multiplicative.ofAdd t))⁻¹ = twX₀ p k (Multiplicative.ofAdd (-t)) := by
      rw [← map_inv, ← ofAdd_neg]
    refine conj_sup_mem_of_mem (R := (twX₃ p k).range) (N := twU₄₅₆ p k)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_) hn
    · rcases hx with ⟨s, rfl⟩
      induction s using Multiplicative.rec with | ofAdd s =>
      obtain ⟨c₄, c₅, c₆, hrel⟩ := twX₀_mul_twX₃_mul_neg hk t s
      rw [hneg, hrel]
      exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
        (Subgroup.mem_sup_left ⟨Multiplicative.ofAdd s, rfl⟩)
        (Subgroup.mem_sup_right (Subgroup.mem_sup_left ⟨Multiplicative.ofAdd c₄, rfl⟩)))
        (Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_sup_left
          ⟨Multiplicative.ofAdd c₅, rfl⟩))))
        (Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_sup_right
          ⟨Multiplicative.ofAdd c₆, rfl⟩)))
    · refine conj_sup_mem_of_mem (R := (twX₄ p k).range) (N := twU₅₆ p k)
        (fun x hx ↦ ?_) (fun x hx ↦ ?_) hx
      · rcases hx with ⟨s, rfl⟩
        induction s using Multiplicative.rec with | ofAdd s =>
        obtain ⟨w, hw⟩ := twX₀_mul_twX₄_mul_neg hk t s
        rw [hneg, hw]
        exact Subgroup.mem_sup_right (Subgroup.mul_mem _
          (Subgroup.mem_sup_left ⟨Multiplicative.ofAdd s, rfl⟩)
          (Subgroup.mem_sup_right (Subgroup.mem_sup_left ⟨Multiplicative.ofAdd w, rfl⟩)))
      · refine conj_sup_mem_of_mem (R := (twX₅ p k).range) (N := (twX₆ p k).range)
          (fun x hx ↦ ?_) (fun x hx ↦ ?_) hx
        · rcases hx with ⟨v, rfl⟩
          induction v using Multiplicative.rec with | ofAdd v =>
          have hc : twX₀ p k (Multiplicative.ofAdd t) * twX₅ p k (Multiplicative.ofAdd v) =
              twX₅ p k (Multiplicative.ofAdd v) * twX₀ p k (Multiplicative.ofAdd t) := by
            rw [twX₀_apply, twX₅_apply]
            exact d4TripleRoot₀_comm_d4RootX₅ (GaloisField p (3 * k)) t _ _
              (v : GaloisField p (3 * k))
          rw [hc, mul_assoc, mul_inv_cancel, mul_one]
          exact Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_sup_left
            ⟨Multiplicative.ofAdd v, rfl⟩))
        · rcases hx with ⟨v, rfl⟩
          induction v using Multiplicative.rec with | ofAdd v =>
          have hc : twX₀ p k (Multiplicative.ofAdd t) * twX₆ p k (Multiplicative.ofAdd v) =
              twX₆ p k (Multiplicative.ofAdd v) * twX₀ p k (Multiplicative.ofAdd t) := by
            rw [twX₀_apply, twX₆_apply]
            exact d4TripleRoot₀_comm_d4RootX₆ (GaloisField p (3 * k)) t _ _
              (v : GaloisField p (3 * k))
          rw [hc, mul_assoc, mul_inv_cancel, mul_one]
          exact Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_sup_right
            ⟨Multiplicative.ofAdd v, rfl⟩))
  have hnorm₁U₁' : ∀ r ∈ (twX₀ p k).range, ∀ n ∈ twU₁' p k, r * n * r⁻¹ ∈ twU₁' p k := by
    intro r hr n hn
    refine conj_sup_mem_of_mem (R := (twX₂ p k).range) (N := twU₃₄₅₆ p k) (fun x hx ↦ ?_)
      (fun x hx ↦ Subgroup.mem_sup_right (hnorm₁₃₄₅₆ r hr x hx)) hn
    rcases hr with ⟨t, rfl⟩
    rcases hx with ⟨u, rfl⟩
    induction t using Multiplicative.rec with | ofAdd t =>
    induction u using Multiplicative.rec with | ofAdd u =>
    have hneg : (twX₀ p k (Multiplicative.ofAdd t))⁻¹ = twX₀ p k (Multiplicative.ofAdd (-t)) := by
      rw [← map_inv, ← ofAdd_neg]
    obtain ⟨c₃, c₄, c₅, c₆, hrel⟩ := twX₀_mul_twX₂_mul_neg hk t u
    rw [hneg, hrel]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.mem_sup_left ⟨Multiplicative.ofAdd u, rfl⟩)
      (Subgroup.mem_sup_right (Subgroup.mem_sup_left ⟨Multiplicative.ofAdd c₃, rfl⟩)))
      (Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_sup_left
        ⟨Multiplicative.ofAdd c₄, rfl⟩))))
      (Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_sup_right
        (Subgroup.mem_sup_left ⟨Multiplicative.ofAdd c₅, rfl⟩)))))
      (Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_sup_right
        (Subgroup.mem_sup_right ⟨Multiplicative.ofAdd c₆, rfl⟩))))
  exact ⟨hnorm₂₃₄₅₆, hnorm₁₃₄₅₆, hnorm₁U₁'⟩

private lemma tw_alternatingLeft_conj_twX₀ {p k : ℕ} [Fact p.Prime] {m : ℕ} (hm : m < 6)
    (t : GaloisField p (3 * k)) :
    (alternatingLeft (d4TrialityWeylShort (GaloisField p (3 * k)))
        (d4TrialityWeylLong (GaloisField p (3 * k))) m)⁻¹ *
      twX₀ p k (Multiplicative.ofAdd t) *
      alternatingLeft (d4TrialityWeylShort (GaloisField p (3 * k)))
        (d4TrialityWeylLong (GaloisField p (3 * k))) m ∈ twU₀ p k := by
  let n₁ := d4TrialityWeylLong (GaloisField p (3 * k))
  let n₂ := d4TrialityWeylShort (GaloisField p (3 * k))
  change (alternatingLeft n₂ n₁ m)⁻¹ * twX₀ p k (Multiplicative.ofAdd t) *
    alternatingLeft n₂ n₁ m ∈ twU₀ p k
  interval_cases m
  · rw [alternatingLeft_zero, inv_one, one_mul, mul_one]
    exact Subgroup.mem_sup_left ⟨Multiplicative.ofAdd t, rfl⟩
  · rw [alternatingLeft_succ, alternatingLeft_zero, mul_one]
    exact Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_sup_left
      ⟨Multiplicative.ofAdd t, (twX₃_eq_conj (Multiplicative.ofAdd t)).symm⟩))
  · have ha2 : alternatingLeft n₂ n₁ 2 = n₂ * n₁ := by
      simp only [alternatingLeft_succ, alternatingLeft_zero, mul_one]
    rw [ha2]
    have h1 : (n₂ * n₁)⁻¹ * twX₀ p k (Multiplicative.ofAdd t) * (n₂ * n₁) =
        n₁⁻¹ * (n₂⁻¹ * twX₀ p k (Multiplicative.ofAdd t) * n₂) * n₁ := by group
    rw [h1, ← twX₃_eq_conj]
    exact Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_sup_right
      (Subgroup.mem_sup_left ⟨Multiplicative.ofAdd t,
        (twX₄_eq_conj (Multiplicative.ofAdd t)).symm⟩)))
  · have ha3 : alternatingLeft n₂ n₁ 3 = n₂ * n₁ * n₂ := by
      simp only [alternatingLeft_succ, alternatingLeft_zero, mul_one, mul_assoc]
    rw [ha3]
    have h1 : (n₂ * n₁ * n₂)⁻¹ * twX₀ p k (Multiplicative.ofAdd t) * (n₂ * n₁ * n₂) =
        n₂⁻¹ * (n₁⁻¹ * (n₂⁻¹ * twX₀ p k (Multiplicative.ofAdd t) * n₂) * n₁) * n₂ := by group
    rw [h1, ← twX₃_eq_conj, ← twX₄_eq_conj]
    exact Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_sup_right
      (Subgroup.mem_sup_left ⟨Multiplicative.ofAdd t, by
        simp only [twX₄_apply, n₂]
        exact (d4TrialityWeylShort_inv_conj_d4TripleRoot₄ (GaloisField p (3 * k)) t
          (frRingHom p k t) (frRingHom p k (frRingHom p k t))).symm⟩)))
  · have ha4 : alternatingLeft n₂ n₁ 4 = n₂ * n₁ * n₂ * n₁ := by
      simp only [alternatingLeft_succ, alternatingLeft_zero, mul_one, mul_assoc]
    rw [ha4]
    have h1 : (n₂ * n₁ * n₂ * n₁)⁻¹ * twX₀ p k (Multiplicative.ofAdd t) * (n₂ * n₁ * n₂ * n₁) =
        n₁⁻¹ * (n₂⁻¹ * (n₁⁻¹ * (n₂⁻¹ * twX₀ p k (Multiplicative.ofAdd t) * n₂) *
          n₁) * n₂) * n₁ := by group
    have h4 : n₂⁻¹ * twX₄ p k (Multiplicative.ofAdd t) * n₂ =
        twX₄ p k (Multiplicative.ofAdd t) := by
      simp only [twX₄_apply, n₂]
      exact d4TrialityWeylShort_inv_conj_d4TripleRoot₄ (GaloisField p (3 * k)) t
        (frRingHom p k t) (frRingHom p k (frRingHom p k t))
    rw [h1, ← twX₃_eq_conj, ← twX₄_eq_conj, h4]
    refine Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_sup_left
      ⟨Multiplicative.ofAdd (-t), ?_⟩))
    simp only [twX₄_apply, twX₃_apply, map_neg, n₁]
    exact (d4TrialityWeylLong_inv_conj_d4TripleRoot₄ (GaloisField p (3 * k)) t
      (frRingHom p k t) (frRingHom p k (frRingHom p k t))).symm
  · have ha5 : alternatingLeft n₂ n₁ 5 = n₂ * n₁ * n₂ * n₁ * n₂ := by
      simp only [alternatingLeft_succ, alternatingLeft_zero, mul_one, mul_assoc]
    rw [ha5]
    have h1 : (n₂ * n₁ * n₂ * n₁ * n₂)⁻¹ * twX₀ p k (Multiplicative.ofAdd t) *
          (n₂ * n₁ * n₂ * n₁ * n₂) =
        n₂⁻¹ * (n₁⁻¹ * (n₂⁻¹ * (n₁⁻¹ * (n₂⁻¹ * twX₀ p k (Multiplicative.ofAdd t) * n₂) *
          n₁) * n₂) * n₁) * n₂ := by group
    have h4 : n₂⁻¹ * twX₄ p k (Multiplicative.ofAdd t) * n₂ =
        twX₄ p k (Multiplicative.ofAdd t) := by
      simp only [twX₄_apply, n₂]
      exact d4TrialityWeylShort_inv_conj_d4TripleRoot₄ (GaloisField p (3 * k)) t
        (frRingHom p k t) (frRingHom p k (frRingHom p k t))
    have h5 : n₁⁻¹ * twX₄ p k (Multiplicative.ofAdd t) * n₁ =
        twX₃ p k (Multiplicative.ofAdd (-t)) := by
      simp only [twX₄_apply, twX₃_apply, map_neg, n₁]
      exact d4TrialityWeylLong_inv_conj_d4TripleRoot₄ (GaloisField p (3 * k)) t
        (frRingHom p k t) (frRingHom p k (frRingHom p k t))
    rw [h1, ← twX₃_eq_conj, ← twX₄_eq_conj, h4, h5]
    refine Subgroup.mem_sup_left ⟨Multiplicative.ofAdd t, ?_⟩
    simp only [twX₃_apply, twX₀_apply, map_neg, n₂]
    have hconj := (d4TrialityWeylShort_inv_conj_d4TripleRoot₃ (GaloisField p (3 * k))
      (-t) (-frRingHom p k t) (-frRingHom p k (frRingHom p k t))).symm
    rw [neg_neg, neg_neg, neg_neg] at hconj
    exact hconj

private lemma tw_alternatingLeft_conj_twX₂ {p k : ℕ} [Fact p.Prime] {m : ℕ} (hm : m < 6)
    (u : BaseField p k) :
    (alternatingLeft (d4TrialityWeylLong (GaloisField p (3 * k)))
        (d4TrialityWeylShort (GaloisField p (3 * k))) m)⁻¹ *
      twX₂ p k (Multiplicative.ofAdd u) *
      alternatingLeft (d4TrialityWeylLong (GaloisField p (3 * k)))
        (d4TrialityWeylShort (GaloisField p (3 * k))) m ∈ twU₀ p k := by
  let n₁ := d4TrialityWeylLong (GaloisField p (3 * k))
  let n₂ := d4TrialityWeylShort (GaloisField p (3 * k))
  change (alternatingLeft n₁ n₂ m)⁻¹ * twX₂ p k (Multiplicative.ofAdd u) *
    alternatingLeft n₁ n₂ m ∈ twU₀ p k
  interval_cases m
  · rw [alternatingLeft_zero, inv_one, one_mul, mul_one]
    exact Subgroup.mem_sup_right (Subgroup.mem_sup_left ⟨Multiplicative.ofAdd u, rfl⟩)
  · rw [alternatingLeft_succ, alternatingLeft_zero, mul_one]
    exact Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_sup_right
      (Subgroup.mem_sup_right (Subgroup.mem_sup_left
        ⟨Multiplicative.ofAdd u, (twX₅_eq_conj (Multiplicative.ofAdd u)).symm⟩))))
  · have ha2 : alternatingLeft n₁ n₂ 2 = n₁ * n₂ := by
      simp only [alternatingLeft_succ, alternatingLeft_zero, mul_one]
    rw [ha2]
    have h1 : (n₁ * n₂)⁻¹ * twX₂ p k (Multiplicative.ofAdd u) * (n₁ * n₂) =
        n₂⁻¹ * (n₁⁻¹ * twX₂ p k (Multiplicative.ofAdd u) * n₁) * n₂ := by group
    rw [h1, ← twX₅_eq_conj]
    exact Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_sup_right
      (Subgroup.mem_sup_right (Subgroup.mem_sup_right ⟨Multiplicative.ofAdd u,
        (twX₆_eq_conj (Multiplicative.ofAdd u)).symm⟩))))
  · have ha3 : alternatingLeft n₁ n₂ 3 = n₁ * n₂ * n₁ := by
      simp only [alternatingLeft_succ, alternatingLeft_zero, mul_one, mul_assoc]
    rw [ha3]
    have h1 : (n₁ * n₂ * n₁)⁻¹ * twX₂ p k (Multiplicative.ofAdd u) * (n₁ * n₂ * n₁) =
        n₁⁻¹ * (n₂⁻¹ * (n₁⁻¹ * twX₂ p k (Multiplicative.ofAdd u) * n₁) * n₂) * n₁ := by group
    rw [h1, ← twX₅_eq_conj, ← twX₆_eq_conj]
    exact Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_sup_right
      (Subgroup.mem_sup_right (Subgroup.mem_sup_right ⟨Multiplicative.ofAdd u, by
        simp only [twX₆_apply, n₁]
        exact (d4TrialityWeylLong_inv_conj_d4RootX₆ (GaloisField p (3 * k))
          (u : GaloisField p (3 * k))).symm⟩))))
  · have ha4 : alternatingLeft n₁ n₂ 4 = n₁ * n₂ * n₁ * n₂ := by
      simp only [alternatingLeft_succ, alternatingLeft_zero, mul_one, mul_assoc]
    rw [ha4]
    have h1 : (n₁ * n₂ * n₁ * n₂)⁻¹ * twX₂ p k (Multiplicative.ofAdd u) * (n₁ * n₂ * n₁ * n₂) =
        n₂⁻¹ * (n₁⁻¹ * (n₂⁻¹ * (n₁⁻¹ * twX₂ p k (Multiplicative.ofAdd u) * n₁) *
          n₂) * n₁) * n₂ := by group
    have h4 : n₁⁻¹ * twX₆ p k (Multiplicative.ofAdd u) * n₁ =
        twX₆ p k (Multiplicative.ofAdd u) := by
      simp only [twX₆_apply, n₁]
      exact d4TrialityWeylLong_inv_conj_d4RootX₆ (GaloisField p (3 * k))
        (u : GaloisField p (3 * k))
    rw [h1, ← twX₅_eq_conj, ← twX₆_eq_conj, h4]
    refine Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_sup_right
      (Subgroup.mem_sup_right (Subgroup.mem_sup_left ⟨Multiplicative.ofAdd (-u), ?_⟩))))
    simp only [twX₆_apply, twX₅_apply, NegMemClass.coe_neg, n₂]
    exact (d4TrialityWeylShort_inv_conj_d4RootX₆ (GaloisField p (3 * k))
      (u : GaloisField p (3 * k))).symm
  · have ha5 : alternatingLeft n₁ n₂ 5 = n₁ * n₂ * n₁ * n₂ * n₁ := by
      simp only [alternatingLeft_succ, alternatingLeft_zero, mul_one, mul_assoc]
    rw [ha5]
    have h1 : (n₁ * n₂ * n₁ * n₂ * n₁)⁻¹ * twX₂ p k (Multiplicative.ofAdd u) *
          (n₁ * n₂ * n₁ * n₂ * n₁) =
        n₁⁻¹ * (n₂⁻¹ * (n₁⁻¹ * (n₂⁻¹ * (n₁⁻¹ * twX₂ p k (Multiplicative.ofAdd u) * n₁) *
          n₂) * n₁) * n₂) * n₁ := by group
    have h4 : n₁⁻¹ * twX₆ p k (Multiplicative.ofAdd u) * n₁ =
        twX₆ p k (Multiplicative.ofAdd u) := by
      simp only [twX₆_apply, n₁]
      exact d4TrialityWeylLong_inv_conj_d4RootX₆ (GaloisField p (3 * k))
        (u : GaloisField p (3 * k))
    have h5 : n₂⁻¹ * twX₆ p k (Multiplicative.ofAdd u) * n₂ =
        twX₅ p k (Multiplicative.ofAdd (-u)) := by
      simp only [twX₆_apply, twX₅_apply, NegMemClass.coe_neg, n₂]
      exact d4TrialityWeylShort_inv_conj_d4RootX₆ (GaloisField p (3 * k))
        (u : GaloisField p (3 * k))
    rw [h1, ← twX₅_eq_conj, ← twX₆_eq_conj, h4, h5]
    refine Subgroup.mem_sup_right (Subgroup.mem_sup_left ⟨Multiplicative.ofAdd u, ?_⟩)
    simp only [twX₅_apply, twX₂_apply, n₁, NegMemClass.coe_neg]
    have hconj := (d4TrialityWeylLong_inv_conj_d4RootX₅ (GaloisField p (3 * k))
      (-(u : GaloisField p (3 * k)))).symm
    rw [neg_neg] at hconj
    exact hconj

private lemma exists_twistedTrialityHexagon_primePow {p k : ℕ} (hp : Nat.Prime p) (hk : 0 < k) :
    ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L),
      IsGeneralizedPolygon P L 6 ∧ HasPolygonOrder P L (p ^ k) ((p ^ k) ^ 3) := by
  have : Fact p.Prime := ⟨hp⟩
  let σ := steinbergEnd p k
  let e := Generated.Positive.weightOrderEquiv
  let emb : points (GaloisField p (3 * k)) →* GL (Fin 24) (GaloisField p (3 * k)) :=
    (e.reindexGL (GaloisField p (3 * k))).toMonoidHom.comp
      (points (GaloisField p (3 * k))).subtype
  have hemb : Function.Injective emb :=
    (e.reindexGL (GaloisField p (3 * k))).injective.comp
      (points (GaloisField p (3 * k))).subtype_injective
  let n₁ : points (GaloisField p (3 * k)) := d4TrialityWeylLong (GaloisField p (3 * k))
  let n₂ : points (GaloisField p (3 * k)) := d4TrialityWeylShort (GaloisField p (3 * k))
  let Hpts : Subgroup (points (GaloisField p (3 * k))) :=
    (weightTorusPoints (GaloisField p (3 * k))).range ⊓ MonoidHom.eqLocus σ (MonoidHom.id _)
  let U₁pts : Subgroup (points (GaloisField p (3 * k))) := (twX₀ p k).range
  let U₂pts : Subgroup (points (GaloisField p (3 * k))) := (twX₂ p k).range
  let U₃pts : Subgroup (points (GaloisField p (3 * k))) := (twX₃ p k).range
  let U₄pts : Subgroup (points (GaloisField p (3 * k))) := (twX₄ p k).range
  let U₅pts : Subgroup (points (GaloisField p (3 * k))) := (twX₅ p k).range
  let U₆pts : Subgroup (points (GaloisField p (3 * k))) := (twX₆ p k).range
  let U₃₄₅₆pts := twU₃₄₅₆ p k
  let U₁'pts := twU₁' p k
  let U₂'pts := twU₂' p k
  let U₀pts := twU₀ p k
  obtain ⟨hnorm₂₃₄₅₆, hnorm₁₃₄₅₆, hnorm₁U₁'⟩ := tw_norm_tower (p := p) (k := k) hk
  have hU₀_upper : U₀pts.map emb ≤ upperUnitriangularGroup (Fin 24) (GaloisField p (3 * k)) :=
    tw_U_upper
  have hH_norm_U₁ : ∀ h ∈ Hpts, ∀ u ∈ U₁pts, h * u * h⁻¹ ∈ U₁pts := by
    rintro h ⟨⟨s, rfl⟩, hs⟩ _ ⟨t, rfl⟩
    induction t using Multiplicative.rec with | ofAdd t =>
    obtain ⟨t', ht'⟩ := norm_twX₀_of_steinberg hk hs t
    exact ⟨Multiplicative.ofAdd t', ht'⟩
  have hH_norm_U₂ : ∀ h ∈ Hpts, ∀ u ∈ U₂pts, h * u * h⁻¹ ∈ U₂pts := by
    rintro h ⟨⟨s, rfl⟩, hs⟩ _ ⟨u, rfl⟩
    induction u using Multiplicative.rec with | ofAdd u =>
    obtain ⟨u', hu'⟩ := norm_twX₂_of_steinberg hs u
    exact ⟨Multiplicative.ofAdd u', hu'⟩
  have hn₁_norm : ∀ h ∈ Hpts, n₁ * h * n₁⁻¹ ∈ Hpts := by
    rintro h ⟨ht, hs⟩
    change σ h = h at hs
    refine mem_Hpts_of_steinberg
      (mem_normalizer_of_subgroup_norm
        (d4TrialityWeylLong_mem_normalizer_weightTorusPoints _) ht) ?_
    rw [map_mul, map_mul, map_inv, steinbergEnd_weylLong, hs]
  have hn₂_norm : ∀ h ∈ Hpts, n₂ * h * n₂⁻¹ ∈ Hpts := by
    rintro h ⟨ht, hs⟩
    change σ h = h at hs
    refine mem_Hpts_of_steinberg
      (mem_normalizer_of_subgroup_norm
        (d4TrialityWeylShort_mem_normalizer_weightTorusPoints _) ht) ?_
    rw [map_mul, map_mul, map_inv, steinbergEnd_weylShort, hs]
  have hconj_n₂_U₁ : ∀ h ∈ Hpts, ∀ u ∈ U₃pts, h * u * h⁻¹ ∈ U₃pts := by
    rintro h hh _ ⟨t, rfl⟩
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ : ∃ g ∈ U₁pts,
        g = (n₂ * h * n₂⁻¹) * twX₀ p k t * (n₂ * h * n₂⁻¹)⁻¹ :=
      ⟨_, hH_norm_U₁ (n₂ * h * n₂⁻¹) (hn₂_norm h hh) _ ⟨t, rfl⟩, rfl⟩
    have hrewrite : h * twX₃ p k t * h⁻¹ =
        n₂⁻¹ * ((n₂ * h * n₂⁻¹) * twX₀ p k t * (n₂ * h * n₂⁻¹)⁻¹) * n₂ := by
      rw [twX₃_eq_conj t]; dsimp only [n₂]; group
    rw [hrewrite, ← hy, ← twX₃_eq_conj y]
    exact ⟨y, rfl⟩
  have hconj_n₁_U₃ : ∀ h ∈ Hpts, ∀ u ∈ U₄pts, h * u * h⁻¹ ∈ U₄pts := by
    rintro h hh _ ⟨t, rfl⟩
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ : ∃ g ∈ U₃pts,
        g = (n₁ * h * n₁⁻¹) * twX₃ p k t * (n₁ * h * n₁⁻¹)⁻¹ :=
      ⟨_, hconj_n₂_U₁ (n₁ * h * n₁⁻¹) (hn₁_norm h hh) _ ⟨t, rfl⟩, rfl⟩
    have hrewrite : h * twX₄ p k t * h⁻¹ =
        n₁⁻¹ * ((n₁ * h * n₁⁻¹) * twX₃ p k t * (n₁ * h * n₁⁻¹)⁻¹) * n₁ := by
      rw [twX₄_eq_conj t]; dsimp only [n₁]; group
    rw [hrewrite, ← hy, ← twX₄_eq_conj y]
    exact ⟨y, rfl⟩
  have hconj_n₁_U₂ : ∀ h ∈ Hpts, ∀ u ∈ U₅pts, h * u * h⁻¹ ∈ U₅pts := by
    rintro h hh _ ⟨u, rfl⟩
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ : ∃ g ∈ U₂pts,
        g = (n₁ * h * n₁⁻¹) * twX₂ p k u * (n₁ * h * n₁⁻¹)⁻¹ :=
      ⟨_, hH_norm_U₂ (n₁ * h * n₁⁻¹) (hn₁_norm h hh) _ ⟨u, rfl⟩, rfl⟩
    have hrewrite : h * twX₅ p k u * h⁻¹ =
        n₁⁻¹ * ((n₁ * h * n₁⁻¹) * twX₂ p k u * (n₁ * h * n₁⁻¹)⁻¹) * n₁ := by
      rw [twX₅_eq_conj u]; dsimp only [n₁]; group
    rw [hrewrite, ← hy, ← twX₅_eq_conj y]
    exact ⟨y, rfl⟩
  have hconj_n₂_U₅ : ∀ h ∈ Hpts, ∀ u ∈ U₆pts, h * u * h⁻¹ ∈ U₆pts := by
    rintro h hh _ ⟨u, rfl⟩
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ : ∃ g ∈ U₅pts,
        g = (n₂ * h * n₂⁻¹) * twX₅ p k u * (n₂ * h * n₂⁻¹)⁻¹ :=
      ⟨_, hconj_n₁_U₂ (n₂ * h * n₂⁻¹) (hn₂_norm h hh) _ ⟨u, rfl⟩, rfl⟩
    have hrewrite : h * twX₆ p k u * h⁻¹ =
        n₂⁻¹ * ((n₂ * h * n₂⁻¹) * twX₅ p k u * (n₂ * h * n₂⁻¹)⁻¹) * n₂ := by
      rw [twX₆_eq_conj u]; dsimp only [n₂]; group
    rw [hrewrite, ← hy, ← twX₆_eq_conj y]
    exact ⟨y, rfl⟩
  have hH_norm_U₀ : ∀ h ∈ Hpts, ∀ u ∈ U₀pts, h * u * h⁻¹ ∈ U₀pts := by
    intro h hh u hu
    have hle : U₀pts ≤ Subgroup.comap (MulAut.conj h).toMonoidHom U₀pts := by
      refine sup_le ?_ (sup_le ?_ (sup_le ?_ (sup_le ?_ (sup_le ?_ ?_))))
      · exact fun x hx ↦ Subgroup.mem_sup_left (hH_norm_U₁ h hh x hx)
      · exact fun x hx ↦ Subgroup.mem_sup_right (Subgroup.mem_sup_left (hH_norm_U₂ h hh x hx))
      · exact fun x hx ↦ Subgroup.mem_sup_right (Subgroup.mem_sup_right
          (Subgroup.mem_sup_left (hconj_n₂_U₁ h hh x hx)))
      · exact fun x hx ↦ Subgroup.mem_sup_right (Subgroup.mem_sup_right
          (Subgroup.mem_sup_right (Subgroup.mem_sup_left (hconj_n₁_U₃ h hh x hx))))
      · exact fun x hx ↦ Subgroup.mem_sup_right (Subgroup.mem_sup_right
          (Subgroup.mem_sup_right (Subgroup.mem_sup_right
            (Subgroup.mem_sup_left (hconj_n₁_U₂ h hh x hx)))))
      · exact fun x hx ↦ Subgroup.mem_sup_right (Subgroup.mem_sup_right
          (Subgroup.mem_sup_right (Subgroup.mem_sup_right
            (Subgroup.mem_sup_right (hconj_n₂_U₅ h hh x hx)))))
    exact hle hu
  have hU₁'_conj_pts : ∀ u ∈ U₁'pts, n₁⁻¹ * u * n₁ ∈ U₀pts := by
    intro u hu
    have hle : U₁'pts ≤ Subgroup.comap (MulAut.conj n₁⁻¹).toMonoidHom U₀pts := by
      refine sup_le ?_ (sup_le ?_ (sup_le ?_ (sup_le ?_ ?_)))
      · rintro _ ⟨v, rfl⟩
        refine Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_sup_right
          (Subgroup.mem_sup_right (Subgroup.mem_sup_left ?_))))
        exact ⟨v, (twX₅_eq_conj v).symm⟩
      · rintro _ ⟨t, rfl⟩
        refine Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_sup_right
          (Subgroup.mem_sup_left ?_)))
        exact ⟨t, (twX₄_eq_conj t).symm⟩
      · rintro _ ⟨t, rfl⟩
        induction t using Multiplicative.rec with | ofAdd t =>
        refine Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_sup_left ?_))
        refine ⟨Multiplicative.ofAdd (-t), ?_⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, twX₄_apply, twX₃_apply,
          map_neg, n₁]
        exact (d4TrialityWeylLong_inv_conj_d4TripleRoot₄ _ t _ _).symm
      · rintro _ ⟨v, rfl⟩
        induction v using Multiplicative.rec with | ofAdd v =>
        refine Subgroup.mem_sup_right (Subgroup.mem_sup_left ?_)
        refine ⟨Multiplicative.ofAdd (-v), ?_⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, twX₅_apply, twX₂_apply,
          NegMemClass.coe_neg, n₁]
        exact (d4TrialityWeylLong_inv_conj_d4RootX₅ _ (v : GaloisField p (3 * k))).symm
      · rintro _ ⟨v, rfl⟩
        induction v using Multiplicative.rec with | ofAdd v =>
        refine Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_sup_right
          (Subgroup.mem_sup_right (Subgroup.mem_sup_right ?_))))
        refine ⟨Multiplicative.ofAdd v, ?_⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, twX₆_apply, n₁]
        exact (d4TrialityWeylLong_inv_conj_d4RootX₆ _ (v : GaloisField p (3 * k))).symm
    exact hle hu
  have hU₂'_conj_pts : ∀ u ∈ U₂'pts, n₂⁻¹ * u * n₂ ∈ U₀pts := by
    intro u hu
    have hle : U₂'pts ≤ Subgroup.comap (MulAut.conj n₂⁻¹).toMonoidHom U₀pts := by
      refine sup_le (sup_le ?_ (sup_le ?_ (sup_le ?_ ?_))) ?_
      · rintro _ ⟨t, rfl⟩
        induction t using Multiplicative.rec with | ofAdd t =>
        refine Subgroup.mem_sup_left ?_
        refine ⟨Multiplicative.ofAdd (-t), ?_⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, twX₃_apply, twX₀_apply,
          map_neg, n₂]
        exact (d4TrialityWeylShort_inv_conj_d4TripleRoot₃ _ t _ _).symm
      · rintro _ ⟨t, rfl⟩
        induction t using Multiplicative.rec with | ofAdd t =>
        refine Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_sup_right
          (Subgroup.mem_sup_left ?_)))
        refine ⟨Multiplicative.ofAdd t, ?_⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, twX₄_apply, n₂]
        exact (d4TrialityWeylShort_inv_conj_d4TripleRoot₄ _ t _ _).symm
      · rintro _ ⟨v, rfl⟩
        refine Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_sup_right
          (Subgroup.mem_sup_right (Subgroup.mem_sup_right ?_))))
        exact ⟨v, (twX₆_eq_conj v).symm⟩
      · rintro _ ⟨v, rfl⟩
        induction v using Multiplicative.rec with | ofAdd v =>
        refine Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_sup_right
          (Subgroup.mem_sup_right (Subgroup.mem_sup_left ?_))))
        refine ⟨Multiplicative.ofAdd (-v), ?_⟩
        simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv, twX₆_apply, twX₅_apply,
          NegMemClass.coe_neg, n₂]
        exact (d4TrialityWeylShort_inv_conj_d4RootX₆ _ (v : GaloisField p (3 * k))).symm
      · rintro _ ⟨t, rfl⟩
        refine Subgroup.mem_sup_right (Subgroup.mem_sup_right (Subgroup.mem_sup_left ?_))
        exact ⟨t, (twX₃_eq_conj t).symm⟩
    exact hle hu
  have hU₁_fac_pts : (U₁'pts : Set (points (GaloisField p (3 * k)))) *
      (U₁pts : Set (points (GaloisField p (3 * k)))) =
      (U₀pts : Set (points (GaloisField p (3 * k)))) :=
    (sup_set_mul_eq_comm U₁pts U₁'pts hnorm₁U₁').symm
  have hU₂_fac_pts : (U₂'pts : Set (points (GaloisField p (3 * k)))) *
      (U₂pts : Set (points (GaloisField p (3 * k)))) =
      (U₀pts : Set (points (GaloisField p (3 * k)))) := by
    have h1 : (U₀pts : Set (points (GaloisField p (3 * k)))) =
        (U₁pts : Set (points (GaloisField p (3 * k)))) *
          (U₁'pts : Set (points (GaloisField p (3 * k)))) :=
      sup_set_mul_eq U₁pts U₁'pts hnorm₁U₁'
    have h2 : (U₁'pts : Set (points (GaloisField p (3 * k)))) =
        (U₃₄₅₆pts : Set (points (GaloisField p (3 * k)))) *
          (U₂pts : Set (points (GaloisField p (3 * k)))) :=
      sup_set_mul_eq_comm U₂pts U₃₄₅₆pts hnorm₂₃₄₅₆
    have h3 : (U₂'pts : Set (points (GaloisField p (3 * k)))) =
        (U₁pts : Set (points (GaloisField p (3 * k)))) *
          (U₃₄₅₆pts : Set (points (GaloisField p (3 * k)))) := by
      change ((U₃₄₅₆pts ⊔ U₁pts : Subgroup (points (GaloisField p (3 * k)))) :
          Set (points (GaloisField p (3 * k)))) = _
      rw [sup_comm]
      exact sup_set_mul_eq U₁pts U₃₄₅₆pts hnorm₁₃₄₅₆
    rw [h3, mul_assoc, ← h2, ← h1]
  have set_mul_map (S₁ S₂ S₀ : Subgroup (points (GaloisField p (3 * k))))
      (h : (S₁ : Set (points (GaloisField p (3 * k)))) *
        (S₂ : Set (points (GaloisField p (3 * k)))) =
        (S₀ : Set (points (GaloisField p (3 * k))))) :
      (S₁.map emb : Set (GL (Fin 24) (GaloisField p (3 * k)))) *
        (S₂.map emb : Set (GL (Fin 24) (GaloisField p (3 * k)))) =
        (S₀.map emb : Set (GL (Fin 24) (GaloisField p (3 * k)))) := by
    ext x
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      have hab : a * b ∈ (S₀ : Set (points (GaloisField p (3 * k)))) := h ▸ ⟨a, ha, b, hb, rfl⟩
      exact ⟨a * b, hab, map_mul emb a b⟩
    · rintro ⟨c, hc, rfl⟩
      have hc' : c ∈ (S₁ : Set (points (GaloisField p (3 * k)))) *
          (S₂ : Set (points (GaloisField p (3 * k)))) := h ▸ hc
      rcases hc' with ⟨a, ha, b, hb, rfl⟩
      exact ⟨emb a, ⟨a, ha, rfl⟩, emb b, ⟨b, hb, rfl⟩, (map_mul emb a b).symm⟩
  have hcard₁ : Nat.card (U₁pts.map emb) = (p ^ k) ^ 3 := by
    have he1 : Nat.card (U₁pts.map emb) = Nat.card U₁pts :=
      Nat.card_congr (Subgroup.equivMapOfInjective U₁pts emb hemb).symm
    have he2 : Nat.card U₁pts = Nat.card (Multiplicative (GaloisField p (3 * k))) := by
      have hinj : Function.Injective (twX₀ p k) := twX₀_injective
      exact Nat.card_congr (Equiv.ofBijective
        (fun x ↦ (⟨twX₀ p k x, ⟨x, rfl⟩⟩ : U₁pts))
        ⟨fun a b h ↦ hinj (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩).symm
    rw [he1, he2]
    change Nat.card (GaloisField p (3 * k)) = (p ^ k) ^ 3
    rw [GaloisField.card p (3 * k) (by omega), Nat.mul_comm 3 k, pow_mul]
  have hcard₂ : Nat.card (U₂pts.map emb) = p ^ k := by
    have he1 : Nat.card (U₂pts.map emb) = Nat.card U₂pts :=
      Nat.card_congr (Subgroup.equivMapOfInjective U₂pts emb hemb).symm
    have he2 : Nat.card U₂pts = Nat.card (Multiplicative (BaseField p k)) := by
      have hinj : Function.Injective (twX₂ p k) := twX₂_injective
      exact Nat.card_congr (Equiv.ofBijective
        (fun x ↦ (⟨twX₂ p k x, ⟨x, rfl⟩⟩ : U₂pts))
        ⟨fun a b h ↦ hinj (congrArg Subtype.val h), fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩).symm
    rw [he1, he2]
    change Nat.card (BaseField p k) = p ^ k
    have hfinrank : Module.finrank (ZMod p) (GaloisField p (3 * k)) = 3 * k :=
      GaloisField.finrank p (by omega)
    have hdvd : k ∣ Module.finrank (ZMod p) (GaloisField p (3 * k)) := by
      rw [hfinrank]
      exact dvd_mul_left k 3
    rw [IntermediateField.natCard_frobeniusPow_of_dvd (K := ZMod p) (L := GaloisField p (3 * k))
      (d := k) hdvd, Nat.card_zmod]
  have hq2 : 2 ≤ p ^ k := (hp.two_le).trans (Nat.le_self_pow hk.ne' p)
  let N₁ : monomialGroup (Fin 24) (GaloisField p (3 * k)) :=
    ⟨emb n₁, d4TrialityWeylLong_mem_monomialGroup _⟩
  let N₂ : monomialGroup (Fin 24) (GaloisField p (3 * k)) :=
    ⟨emb n₂, d4TrialityWeylShort_mem_monomialGroup _⟩
  have hmap_alt (a b : points (GaloisField p (3 * k))) : ∀ m : ℕ,
      emb (alternatingLeft a b m) = alternatingLeft (emb a) (emb b) m := by
    intro m
    induction m generalizing a b with
    | zero => simp [alternatingLeft_zero]
    | succ m ih => simp [alternatingLeft_succ, ih b a]
  refine exists_isGeneralizedPolygon_of_rankTwoSplit (by decide : 3 ≤ 6)
    (Hpts.map emb) (U₀pts.map emb) (U₁pts.map emb) (U₂pts.map emb) (U₁'pts.map emb)
    (U₂'pts.map emb) N₁ N₂ ?_ hU₀_upper ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (Subgroup.map_mono le_sup_left) (Subgroup.map_mono le_sup_right)
    (set_mul_map U₁'pts U₁pts U₀pts hU₁_fac_pts) ?_ ?_ ?_ ?_
    (by rw [hcard₁]; exact hq2.trans (Nat.le_self_pow (by decide) _))
    (Subgroup.map_mono (le_sup_left.trans le_sup_right))
    (Subgroup.map_mono (sup_le (le_sup_right.trans le_sup_right) le_sup_left))
    (set_mul_map U₂'pts U₂pts U₀pts hU₂_fac_pts) ?_ ?_ ?_ ?_
    (by rw [hcard₂]; exact hq2) |>.imp fun P ⟨L, _, _, _, hGP, hOrd⟩ ↦ ?_
  · rintro _ ⟨h, ⟨ht, _⟩, rfl⟩
    exact reindexGL_mem_diagonalTorus_of_mem_range_weightTorusPoints ht
  · rintro _ ⟨h, hh, rfl⟩ _ ⟨u, hu, rfl⟩
    exact ⟨h * u * h⁻¹, hH_norm_U₀ h hh u hu, by simp only [map_mul, map_inv]⟩
  · refine ⟨n₁ * n₁, mem_Hpts_of_steinberg ?_ ?_, map_mul emb n₁ n₁⟩
    · rw [d4TrialityWeylLong_sq_eq]; exact ⟨_, rfl⟩
    · rw [map_mul, steinbergEnd_weylLong]
  · refine ⟨n₂ * n₂, mem_Hpts_of_steinberg ?_ ?_, map_mul emb n₂ n₂⟩
    · rw [d4TrialityWeylShort_sq_eq]; exact ⟨_, rfl⟩
    · rw [map_mul, steinbergEnd_weylShort]
  · rintro _ ⟨h, hh, rfl⟩
    exact ⟨n₁ * h * n₁⁻¹, hn₁_norm h hh, by simp only [N₁, map_mul, map_inv]⟩
  · rintro _ ⟨h, hh, rfl⟩
    exact ⟨n₂ * h * n₂⁻¹, hn₂_norm h hh, by simp only [N₂, map_mul, map_inv]⟩
  · refine ⟨(n₁ * n₂) ^ 6, ?_, by simp only [N₁, N₂, map_pow, map_mul]⟩
    rw [d4TrialityWeylLong_mul_short_pow_six]
    exact Subgroup.one_mem _
  · exact orderOf_monomialPerm_d4TrialityWeyl
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨n₁⁻¹ * u * n₁, hU₁'_conj_pts u hu, by simp only [N₁, map_mul, map_inv]⟩
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    induction t using Multiplicative.rec with | ofAdd t =>
    have hcomm := commute_d4TrialityWeylLong_sq_d4TripleRoot₀ (GaloisField p (3 * k))
      t (frRingHom p k t) (frRingHom p k (frRingHom p k t))
    dsimp only [N₁]
    rw [← map_mul emb n₁ n₁, ← map_inv emb, ← map_mul emb, ← map_mul emb]
    refine ⟨twX₀ p k (Multiplicative.ofAdd t), ⟨Multiplicative.ofAdd t, rfl⟩, congrArg emb ?_⟩
    have heq : (n₁ * n₁)⁻¹ * twX₀ p k (Multiplicative.ofAdd t) * (n₁ * n₁) =
        twX₀ p k (Multiplicative.ofAdd t) := by
      dsimp only [n₁]
      rw [twX₀_apply, mul_assoc, hcomm.symm.eq, ← mul_assoc, inv_mul_cancel, one_mul]
    exact heq.symm
  · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩ hne
    induction t using Multiplicative.rec with | ofAdd t =>
    have ht : t ≠ 0 := by
      intro h0
      subst h0
      exact hne (by simp only [ofAdd_zero, map_one])
    obtain ⟨tor, htor, hbr⟩ := bruhat_twX₀_steinberg hk ht
    refine ⟨emb (twX₀ p k (Multiplicative.ofAdd (-t⁻¹))) * emb tor,
      Subgroup.mul_mem _
        (Subgroup.mem_sup_right ⟨_, Subgroup.mem_sup_left ⟨Multiplicative.ofAdd (-t⁻¹), rfl⟩, rfl⟩)
        (Subgroup.mem_sup_left ⟨tor, htor, rfl⟩),
      emb (twX₀ p k (Multiplicative.ofAdd (-t⁻¹))),
      ⟨_, ⟨Multiplicative.ofAdd (-t⁻¹), rfl⟩, rfl⟩, ?_⟩
    dsimp only [N₁]
    rw [← map_inv emb, ← map_mul emb, ← map_mul emb, hbr, map_mul emb, map_mul emb, map_mul emb]
  · rintro m hm _ ⟨_, ⟨t, rfl⟩, rfl⟩
    induction t using Multiplicative.rec with | ofAdd t =>
    dsimp only [N₁, N₂]
    rw [← hmap_alt n₂ n₁ m, ← map_inv emb, ← map_mul emb, ← map_mul emb]
    exact ⟨_, tw_alternatingLeft_conj_twX₀ hm t, rfl⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨n₂⁻¹ * u * n₂, hU₂'_conj_pts u hu, by simp only [N₂, map_mul, map_inv]⟩
  · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩
    induction u using Multiplicative.rec with | ofAdd u =>
    have hcomm := commute_d4TrialityWeylShort_sq_d4RootX₂ (GaloisField p (3 * k))
      (u : GaloisField p (3 * k))
    dsimp only [N₂]
    rw [← map_mul emb n₂ n₂, ← map_inv emb, ← map_mul emb, ← map_mul emb]
    refine ⟨twX₂ p k (Multiplicative.ofAdd u), ⟨Multiplicative.ofAdd u, rfl⟩, congrArg emb ?_⟩
    have heq : (n₂ * n₂)⁻¹ * twX₂ p k (Multiplicative.ofAdd u) * (n₂ * n₂) =
        twX₂ p k (Multiplicative.ofAdd u) := by
      dsimp only [n₂]
      rw [twX₂_apply, mul_assoc, hcomm.symm.eq, ← mul_assoc, inv_mul_cancel, one_mul]
    exact heq.symm
  · rintro _ ⟨_, ⟨u, rfl⟩, rfl⟩ hne
    induction u using Multiplicative.rec with | ofAdd u =>
    have hu0 : (u : GaloisField p (3 * k)) ≠ 0 := by
      intro h0
      have huK : u = 0 := Subtype.ext h0
      subst huK
      exact hne (by simp only [ofAdd_zero, map_one])
    obtain ⟨tor, htor, hbr⟩ := bruhat_twX₂_steinberg hu0
    refine ⟨emb (twX₂ p k (Multiplicative.ofAdd (-u⁻¹))) * emb tor,
      Subgroup.mul_mem _
        (Subgroup.mem_sup_right ⟨_, Subgroup.mem_sup_right (Subgroup.mem_sup_left
          ⟨Multiplicative.ofAdd (-u⁻¹), rfl⟩), rfl⟩)
        (Subgroup.mem_sup_left ⟨tor, htor, rfl⟩),
      emb (twX₂ p k (Multiplicative.ofAdd (-u⁻¹))),
      ⟨_, ⟨Multiplicative.ofAdd (-u⁻¹), rfl⟩, rfl⟩, ?_⟩
    dsimp only [N₂]
    rw [← map_inv emb, ← map_mul emb, ← map_mul emb, hbr, map_mul emb, map_mul emb, map_mul emb]
  · rintro m hm _ ⟨_, ⟨u, rfl⟩, rfl⟩
    induction u using Multiplicative.rec with | ofAdd u =>
    dsimp only [N₁, N₂]
    rw [← hmap_alt n₁ n₂ m, ← map_inv emb, ← map_mul emb, ← map_mul emb]
    exact ⟨_, tw_alternatingLeft_conj_twX₂ hm u, rfl⟩
  · rw [hcard₁, hcard₂] at hOrd
    exact ⟨L, inferInstance, inferInstance, inferInstance, hGP, hOrd⟩

/-- Existence of Tits's twisted triality generalized `6`-gon `T(q, q ^ 3)` of polygon order
`(q, q ^ 3)` for every prime power `q`. -/
theorem exists_twistedTrialityHexagon {q : ℕ} (hq : IsPrimePow q) :
    ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L),
      IsGeneralizedPolygon P L 6 ∧ HasPolygonOrder P L q (q ^ 3) := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff q).mp hq
  exact exists_twistedTrialityHexagon_primePow hp hk

end HexagonsConstruction

end Configuration
end

