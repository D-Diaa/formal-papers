module

public import PaperLib.Geometry.GeneralizedPolygon.RankTwoSplit

import PaperLib.Geometry.GeneralizedPolygon.ReeOctagonBruhat
import PaperLib.Geometry.GeneralizedPolygon.ReeOctagonRoots
import PaperLib.Geometry.GeneralizedPolygon.ReeOctagonWeyl
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.Algebra.CharP.Frobenius.Fixed

/-!
# Ree–Tits Generalized Octagons

Constructs Tits's classical finite thick generalized `8`-gons `O(2 ^ (2 * e + 1))` of polygon
order `(2 ^ (2 * e + 1), 2 ^ (4 * e + 2))` for every `e : ℕ` via the Ree group
`²F₄(2 ^ (2 * e + 1))` inside `TauCeti.F4ShortRoot.PrimeField.points (GaloisField 2 (2 * e + 1))`
and `Configuration.exists_isGeneralizedPolygon_of_rankTwoSplitOfBorel`.

## Main declarations

- `Configuration.exists_reeTitsOctagon`: for every `e : ℕ`, there exist finite types `P` and `L`
  with `[Membership P L]` forming a thick generalized `8`-gon of polygon order
  `(2 ^ (2 * e + 1), 2 ^ (4 * e + 2))`.
-/

public section

namespace Configuration

open TauCeti TauCeti.F4ShortRoot.PrimeField
open Matrix Matrix.GeneralLinearGroup
open scoped Pointwise

section SemidirectHelper

private def reeSemidirectSubgroup {G : Type*} [Group G] (R N : Subgroup G)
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

private lemma reeSemidirectSubgroup_eq_sup {G : Type*} [Group G] (R N : Subgroup G)
    (hnorm : ∀ r ∈ R, ∀ n ∈ N, r * n * r⁻¹ ∈ N) :
    reeSemidirectSubgroup R N hnorm = R ⊔ N := by
  apply le_antisymm
  · rintro _ ⟨r, hr, n, hn, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left hr) (Subgroup.mem_sup_right hn)
  · refine sup_le (fun r hr ↦ ⟨r, hr, 1, N.one_mem, mul_one r⟩)
      (fun n hn ↦ ⟨1, R.one_mem, n, hn, one_mul n⟩)

private lemma ree_sup_set_mul_eq {G : Type*} [Group G] (R N : Subgroup G)
    (hnorm : ∀ r ∈ R, ∀ n ∈ N, r * n * r⁻¹ ∈ N) :
    ((R ⊔ N : Subgroup G) : Set G) = (R : Set G) * (N : Set G) := by
  rw [← reeSemidirectSubgroup_eq_sup R N hnorm]
  rfl

private lemma ree_sup_set_mul_eq_comm {G : Type*} [Group G] (R N : Subgroup G)
    (hnorm : ∀ r ∈ R, ∀ n ∈ N, r * n * r⁻¹ ∈ N) :
    ((R ⊔ N : Subgroup G) : Set G) = (N : Set G) * (R : Set G) := by
  rw [ree_sup_set_mul_eq R N hnorm]
  ext x
  constructor
  · rintro ⟨r, hr, n, hn, rfl⟩
    exact ⟨r * n * r⁻¹, hnorm r hr n hn, r, hr, by group⟩
  · rintro ⟨n, hn, r, hr, rfl⟩
    refine ⟨r, hr, r⁻¹ * n * r, ?_, by group⟩
    have h := hnorm r⁻¹ (R.inv_mem hr) n hn
    rwa [inv_inv] at h

end SemidirectHelper

section ReeSubgroups

variable {K : Type*} [Field K] [Algebra (ZMod 2) K]

omit [Algebra (ZMod 2) K] in
private lemma theta_ne_zero (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) {z : K}
    (hz : z ≠ 0) : θ z ≠ 0 := by
  intro h
  have h2 : z ^ 2 = 0 := by rw [← hθ z, h, map_zero]
  exact hz (mul_self_eq_zero.mp (by simpa only [sq] using h2))

omit [Algebra (ZMod 2) K] in
private lemma units_map_theta_val (θ : K →+* K) (u : Kˣ) :
    ((Units.map θ.toMonoidHom u : Kˣ) : K) = θ u := rfl

omit [Algebra (ZMod 2) K] in
private lemma units_map_theta_sq (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) (u : Kˣ) :
    Units.map θ.toMonoidHom (Units.map θ.toMonoidHom u) = u ^ 2 := by
  ext
  simpa [Units.map] using hθ (u : K)

private noncomputable def reeTorusHom (θ : K →+* K) : Kˣ × Kˣ →* points K where
  toFun p := reeTorus K p.1 p.2 (Units.map θ.toMonoidHom p.1) (Units.map θ.toMonoidHom p.2)
  map_one' := by
    simp only [reeTorus_def, Prod.fst_one, Prod.snd_one, map_one]
    have h1 : (![1, 1, 1, 1] : Fin 4 → Kˣ) = 1 := by
      ext i; fin_cases i <;> rfl
    rw [h1, map_one]
  map_mul' p q := by
    rw [reeTorus_def, reeTorus_def, reeTorus_def, ← map_mul]
    congr 1
    ext i
    fin_cases i <;> simp

private noncomputable def reeH (θ : K →+* K) : Subgroup (points K) :=
  (reeTorusHom θ).range

private lemma mem_reeH_iff (θ : K →+* K) {g : points K} :
    g ∈ reeH θ ↔
      ∃ u v : Kˣ, g = reeTorus K u v (Units.map θ.toMonoidHom u) (Units.map θ.toMonoidHom v) := by
  simp [reeH, reeTorusHom, Prod.exists, eq_comm]

private noncomputable def reeR0 (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    Subgroup (points K) where
  carrier := {g | ∃ a b : K, g = reeRootZero K a b (θ a) (θ b)}
  one_mem' := ⟨0, 0, by simp [map_zero]⟩
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + b₂ + a₁ * θ a₂, ?_⟩
    rw [reeRootZero_mul, map_add, map_add, map_add, map_mul, hθ]
  inv_mem' := by
    rintro _ ⟨a, b, rfl⟩
    refine ⟨a, b + a * θ a, ?_⟩
    rw [reeRootZero_inv, map_add, map_mul, hθ]

private noncomputable def reeR7 (θ : K →+* K) : Subgroup (points K) where
  carrier := {g | ∃ t : K, g = reeRootSeven K t (θ t)}
  one_mem' := ⟨0, by simp [map_zero]⟩
  mul_mem' := by
    rintro _ _ ⟨t₁, rfl⟩ ⟨t₂, rfl⟩
    exact ⟨t₁ + t₂, by rw [reeRootSeven_mul, map_add]⟩
  inv_mem' := by
    rintro _ ⟨t, rfl⟩
    exact ⟨t, reeRootSeven_inv K t (θ t)⟩

private noncomputable def reeR1 (θ : K →+* K) : Subgroup (points K) :=
  (reeR7 θ).map (MulAut.conj (reeWeylOne K)).toMonoidHom

private noncomputable def reeR6 (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    Subgroup (points K) :=
  (reeR0 θ hθ).map (MulAut.conj (reeWeylTwo K)).toMonoidHom

private noncomputable def reeR5 (θ : K →+* K) : Subgroup (points K) :=
  (reeR1 θ).map (MulAut.conj (reeWeylTwo K)).toMonoidHom

private noncomputable def reeR2 (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    Subgroup (points K) :=
  (reeR6 θ hθ).map (MulAut.conj (reeWeylOne K)).toMonoidHom

private noncomputable def reeR3 (θ : K →+* K) : Subgroup (points K) :=
  (reeR5 θ).map (MulAut.conj (reeWeylOne K)).toMonoidHom

private noncomputable def reeR4 (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    Subgroup (points K) :=
  (reeR2 θ hθ).map (MulAut.conj (reeWeylTwo K)).toMonoidHom

private lemma mem_reeR0_iff (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) {g : points K} :
    g ∈ reeR0 θ hθ ↔ ∃ a b : K, g = reeRootZero K a b (θ a) (θ b) :=
  Iff.rfl

private lemma mem_reeR7_iff (θ : K →+* K) {g : points K} :
    g ∈ reeR7 θ ↔ ∃ t : K, g = reeRootSeven K t (θ t) :=
  Iff.rfl

private lemma mem_reeR1_iff (θ : K →+* K) {g : points K} :
    g ∈ reeR1 θ ↔ ∃ t : K, g = reeRootOne K t (θ t) := by
  simp only [reeR1, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    reeWeylOne_inv, mem_reeR7_iff, reeRootOne_def]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩; exact ⟨_, ⟨t, rfl⟩, rfl⟩

private lemma mem_reeR6_iff (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) {g : points K} :
    g ∈ reeR6 θ hθ ↔ ∃ a b : K, g = reeRootSix K a b (θ a) (θ b) := by
  simp only [reeR6, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    reeWeylTwo_inv, mem_reeR0_iff, reeRootSix_def]
  constructor
  · rintro ⟨_, ⟨a, b, rfl⟩, rfl⟩; exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩; exact ⟨_, ⟨a, b, rfl⟩, rfl⟩

private lemma mem_reeR5_iff (θ : K →+* K) {g : points K} :
    g ∈ reeR5 θ ↔ ∃ t : K, g = reeRootFive K t (θ t) := by
  simp only [reeR5, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    reeWeylTwo_inv, mem_reeR1_iff, reeRootFive_def]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩; exact ⟨_, ⟨t, rfl⟩, rfl⟩

private lemma mem_reeR2_iff (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) {g : points K} :
    g ∈ reeR2 θ hθ ↔ ∃ a b : K, g = reeRootTwo K a b (θ a) (θ b) := by
  simp only [reeR2, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    reeWeylOne_inv, mem_reeR6_iff, reeRootTwo_def]
  constructor
  · rintro ⟨_, ⟨a, b, rfl⟩, rfl⟩; exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩; exact ⟨_, ⟨a, b, rfl⟩, rfl⟩

private lemma mem_reeR3_iff (θ : K →+* K) {g : points K} :
    g ∈ reeR3 θ ↔ ∃ t : K, g = reeRootThree K t (θ t) := by
  simp only [reeR3, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    reeWeylOne_inv, mem_reeR5_iff, reeRootThree_def]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩; exact ⟨_, ⟨t, rfl⟩, rfl⟩

private lemma mem_reeR4_iff (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) {g : points K} :
    g ∈ reeR4 θ hθ ↔ ∃ a b : K, g = reeRootFour K a b (θ a) (θ b) := by
  simp only [reeR4, Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    reeWeylTwo_inv, mem_reeR2_iff, reeRootFour_def]
  constructor
  · rintro ⟨_, ⟨a, b, rfl⟩, rfl⟩; exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩; exact ⟨_, ⟨a, b, rfl⟩, rfl⟩

private noncomputable def reeUmid (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    Subgroup (points K) :=
  reeR1 θ ⊔ reeR2 θ hθ ⊔ reeR3 θ ⊔ reeR4 θ hθ ⊔ reeR5 θ ⊔ reeR6 θ hθ

private noncomputable def reeU1' (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    Subgroup (points K) :=
  reeUmid θ hθ ⊔ reeR7 θ

private noncomputable def reeU2' (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    Subgroup (points K) :=
  reeR0 θ hθ ⊔ reeUmid θ hθ

private noncomputable def reeU0 (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    Subgroup (points K) :=
  reeR0 θ hθ ⊔ reeUmid θ hθ ⊔ reeR7 θ

private lemma reeR1_le_Umid (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    reeR1 θ ≤ reeUmid θ hθ :=
  le_sup_left.trans <| le_sup_left.trans <| le_sup_left.trans <| le_sup_left.trans le_sup_left

private lemma reeR2_le_Umid (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    reeR2 θ hθ ≤ reeUmid θ hθ :=
  le_sup_right.trans <| le_sup_left.trans <| le_sup_left.trans <| le_sup_left.trans le_sup_left

private lemma reeR3_le_Umid (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    reeR3 θ ≤ reeUmid θ hθ :=
  le_sup_right.trans <| le_sup_left.trans <| le_sup_left.trans le_sup_left

private lemma reeR4_le_Umid (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    reeR4 θ hθ ≤ reeUmid θ hθ :=
  le_sup_right.trans <| le_sup_left.trans le_sup_left

private lemma reeR5_le_Umid (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    reeR5 θ ≤ reeUmid θ hθ :=
  le_sup_right.trans le_sup_left

private lemma reeR6_le_Umid (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    reeR6 θ hθ ≤ reeUmid θ hθ :=
  le_sup_right

private lemma reeUmid_le_U1' (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    reeUmid θ hθ ≤ reeU1' θ hθ := le_sup_left

private lemma reeUmid_le_U2' (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    reeUmid θ hθ ≤ reeU2' θ hθ := le_sup_right

private lemma reeU1'_le_U0 (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    reeU1' θ hθ ≤ reeU0 θ hθ :=
  sup_le (le_sup_right.trans le_sup_left) le_sup_right

private lemma reeU2'_le_U0 (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    reeU2' θ hθ ≤ reeU0 θ hθ :=
  le_sup_left

private lemma reeR0_le_U0 (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    reeR0 θ hθ ≤ reeU0 θ hθ :=
  le_sup_left.trans le_sup_left

private lemma reeR7_le_U0 (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    reeR7 θ ≤ reeU0 θ hθ :=
  le_sup_right

private lemma reeU0_eq_R0_sup_U1' (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    reeU0 θ hθ = reeR0 θ hθ ⊔ reeU1' θ hθ := by
  simp only [reeU0, reeU1', sup_assoc]

private lemma reeU0_eq_R7_sup_U2' (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    reeU0 θ hθ = reeR7 θ ⊔ reeU2' θ hθ := by
  rw [sup_comm]; rfl

private lemma reeRootSix_eq_mul_zero (a b ta tb : K) :
    reeRootSix K a b ta tb = reeRootSix K a 0 ta 0 * reeRootSix K 0 b 0 tb := by
  simp only [reeRootSix_def]
  rw [reeRootZero_eq_mul_zero K a b ta tb]
  have hw : reeWeylTwo K * reeWeylTwo K = 1 := reeWeylTwo_mul_self K
  calc reeWeylTwo K * (reeRootZero K a 0 ta 0 * reeRootZero K 0 b 0 tb) * reeWeylTwo K
      = reeWeylTwo K * reeRootZero K a 0 ta 0 * (reeWeylTwo K * reeWeylTwo K) *
          reeRootZero K 0 b 0 tb * reeWeylTwo K := by rw [hw]; group
    _ = _ := by group

private lemma reeRootTwo_eq_mul_zero (a b ta tb : K) :
    reeRootTwo K a b ta tb = reeRootTwo K a 0 ta 0 * reeRootTwo K 0 b 0 tb := by
  simp only [reeRootTwo_def]
  rw [reeRootSix_eq_mul_zero a b ta tb]
  have hw : reeWeylOne K * reeWeylOne K = 1 := reeWeylOne_mul_self K
  calc reeWeylOne K * (reeRootSix K a 0 ta 0 * reeRootSix K 0 b 0 tb) * reeWeylOne K
      = reeWeylOne K * reeRootSix K a 0 ta 0 * (reeWeylOne K * reeWeylOne K) *
          reeRootSix K 0 b 0 tb * reeWeylOne K := by rw [hw]; group
    _ = _ := by group

private lemma reeRootFour_eq_mul_zero (a b ta tb : K) :
    reeRootFour K a b ta tb = reeRootFour K a 0 ta 0 * reeRootFour K 0 b 0 tb := by
  simp only [reeRootFour_def]
  rw [reeRootTwo_eq_mul_zero a b ta tb]
  have hw : reeWeylTwo K * reeWeylTwo K = 1 := reeWeylTwo_mul_self K
  calc reeWeylTwo K * (reeRootTwo K a 0 ta 0 * reeRootTwo K 0 b 0 tb) * reeWeylTwo K
      = reeWeylTwo K * reeRootTwo K a 0 ta 0 * (reeWeylTwo K * reeWeylTwo K) *
          reeRootTwo K 0 b 0 tb * reeWeylTwo K := by rw [hw]; group
    _ = _ := by group

private lemma reeWeylOne_norm_reeH (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2)
    {h : points K} (hh : h ∈ reeH θ) :
    reeWeylOne K * h * (reeWeylOne K)⁻¹ ∈ reeH θ := by
  rw [mem_reeH_iff] at hh ⊢
  rcases hh with ⟨u, v, rfl⟩
  rw [reeWeylOne_inv, reeWeylOne_conj_reeTorus]
  refine ⟨u, Units.map θ.toMonoidHom u * u ^ 2 * v⁻¹, ?_⟩
  congr 1
  simp only [map_mul, map_pow, map_inv, units_map_theta_sq θ hθ]
  ac_rfl

private lemma reeWeylTwo_norm_reeH (θ : K →+* K)
    {h : points K} (hh : h ∈ reeH θ) :
    reeWeylTwo K * h * (reeWeylTwo K)⁻¹ ∈ reeH θ := by
  rw [mem_reeH_iff] at hh ⊢
  rcases hh with ⟨u, v, rfl⟩
  rw [reeWeylTwo_inv, reeWeylTwo_conj_reeTorus]
  refine ⟨v * u⁻¹, v, ?_⟩
  simp only [map_mul, map_inv]

private lemma reeH_norm_reeR0 (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2)
    {h u : points K} (hh : h ∈ reeH θ) (hu : u ∈ reeR0 θ hθ) :
    h * u * h⁻¹ ∈ reeR0 θ hθ := by
  rw [mem_reeH_iff] at hh
  rw [mem_reeR0_iff] at hu ⊢
  rcases hh with ⟨u₀, v₀, rfl⟩
  rcases hu with ⟨a, b, rfl⟩
  rw [reeTorus_conj_reeRootZero]
  dsimp only
  let c₂ : Kˣ := v₀ ^ 2 * (Units.map θ.toMonoidHom v₀)⁻¹ * u₀⁻¹
  let c₁ : Kˣ := (Units.map θ.toMonoidHom v₀) ^ 2 * v₀⁻¹ ^ 2 * (Units.map θ.toMonoidHom u₀)⁻¹
  have hc : Units.map θ.toMonoidHom c₂ = c₁ := by
    simp only [c₂, c₁, map_mul, map_pow, map_inv, units_map_theta_sq θ hθ, inv_pow]
  have hc2 : θ (c₂ : K) = (c₁ : K) := by
    rw [← units_map_theta_val θ c₂, hc]
  have hc1 : θ (c₁ : K) = (c₂ : K) ^ 2 := by
    rw [← hc2, hθ]
  refine ⟨(c₂ : K) * a, (c₂ : K) * (c₁ : K) * b, ?_⟩
  simp only [map_mul, hc2, hc1]
  congr 1
  ring

private lemma reeH_norm_reeR7 (θ : K →+* K)
    {h u : points K} (hh : h ∈ reeH θ) (hu : u ∈ reeR7 θ) :
    h * u * h⁻¹ ∈ reeR7 θ := by
  rw [mem_reeH_iff] at hh
  rw [mem_reeR7_iff] at hu ⊢
  rcases hh with ⟨u₀, v₀, rfl⟩
  rcases hu with ⟨t, rfl⟩
  rw [reeTorus_conj_reeRootSeven]
  refine ⟨↑(u₀ ^ 2 * v₀⁻¹) * t, ?_⟩
  have hcoeff : θ ↑(u₀ ^ 2 * v₀⁻¹) =
      ↑((Units.map θ.toMonoidHom u₀) ^ 2 * (Units.map θ.toMonoidHom v₀)⁻¹) := by
    rw [← units_map_theta_val θ (u₀ ^ 2 * v₀⁻¹), map_mul, map_pow, map_inv]
  rw [map_mul, hcoeff]

private lemma reeH_norm_conj_subgroup {H S : Subgroup (points K)} {n : points K}
    (hn2 : n * n = 1) (hnH : ∀ h ∈ H, n * h * n⁻¹ ∈ H)
    (hHS : ∀ h ∈ H, ∀ s ∈ S, h * s * h⁻¹ ∈ S) :
    ∀ h ∈ H, ∀ s ∈ S.map (MulAut.conj n).toMonoidHom,
      h * s * h⁻¹ ∈ S.map (MulAut.conj n).toMonoidHom := by
  have hni : n⁻¹ = n := inv_eq_of_mul_eq_one_right hn2
  rintro h hh _ ⟨s, hs, rfl⟩
  have hh' : n * h * n⁻¹ ∈ H := hnH h hh
  refine ⟨(n * h * n⁻¹) * s * (n * h * n⁻¹)⁻¹, hHS _ hh' s hs, ?_⟩
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, hni, _root_.mul_inv_rev]
  calc n * (n * h * n * s * (n * (h⁻¹ * n))) * n
      = (n * n) * h * (n * s * n) * h⁻¹ * (n * n) := by group
    _ = h * (n * s * n) * h⁻¹ := by rw [hn2]; group

private lemma reeH_norm_reeU0 (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2)
    {h u : points K} (hh : h ∈ reeH θ) (hu : u ∈ reeU0 θ hθ) :
    h * u * h⁻¹ ∈ reeU0 θ hθ := by
  have h0 : ∀ h ∈ reeH θ, ∀ s ∈ reeR0 θ hθ, h * s * h⁻¹ ∈ reeR0 θ hθ :=
    fun _ hh _ hs ↦ reeH_norm_reeR0 θ hθ hh hs
  have h7 : ∀ h ∈ reeH θ, ∀ s ∈ reeR7 θ, h * s * h⁻¹ ∈ reeR7 θ :=
    fun _ hh _ hs ↦ reeH_norm_reeR7 θ hh hs
  have hn1 : ∀ h ∈ reeH θ, reeWeylOne K * h * (reeWeylOne K)⁻¹ ∈ reeH θ :=
    fun _ hh ↦ reeWeylOne_norm_reeH θ hθ hh
  have hn2 : ∀ h ∈ reeH θ, reeWeylTwo K * h * (reeWeylTwo K)⁻¹ ∈ reeH θ :=
    fun _ hh ↦ reeWeylTwo_norm_reeH θ hh
  have h1 := reeH_norm_conj_subgroup (reeWeylOne_mul_self K) hn1 h7
  have h6 := reeH_norm_conj_subgroup (reeWeylTwo_mul_self K) hn2 h0
  have h5 := reeH_norm_conj_subgroup (reeWeylTwo_mul_self K) hn2 h1
  have h2 := reeH_norm_conj_subgroup (reeWeylOne_mul_self K) hn1 h6
  have h3 := reeH_norm_conj_subgroup (reeWeylOne_mul_self K) hn1 h5
  have h4 := reeH_norm_conj_subgroup (reeWeylTwo_mul_self K) hn2 h2
  have hle : reeU0 θ hθ ≤ Subgroup.comap (MulAut.conj h).toMonoidHom (reeU0 θ hθ) := by
    refine sup_le (sup_le ?_ (sup_le (sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_) ?_)) ?_
    · exact fun s hs ↦ reeR0_le_U0 θ hθ (h0 h hh s hs)
    · exact fun s hs ↦ (reeR1_le_Umid θ hθ |>.trans (reeUmid_le_U1' θ hθ) |>.trans
        (reeU1'_le_U0 θ hθ)) (h1 h hh s hs)
    · exact fun s hs ↦ (reeR2_le_Umid θ hθ |>.trans (reeUmid_le_U1' θ hθ) |>.trans
        (reeU1'_le_U0 θ hθ)) (h2 h hh s hs)
    · exact fun s hs ↦ (reeR3_le_Umid θ hθ |>.trans (reeUmid_le_U1' θ hθ) |>.trans
        (reeU1'_le_U0 θ hθ)) (h3 h hh s hs)
    · exact fun s hs ↦ (reeR4_le_Umid θ hθ |>.trans (reeUmid_le_U1' θ hθ) |>.trans
        (reeU1'_le_U0 θ hθ)) (h4 h hh s hs)
    · exact fun s hs ↦ (reeR5_le_Umid θ hθ |>.trans (reeUmid_le_U1' θ hθ) |>.trans
        (reeU1'_le_U0 θ hθ)) (h5 h hh s hs)
    · exact fun s hs ↦ (reeR6_le_Umid θ hθ |>.trans (reeUmid_le_U1' θ hθ) |>.trans
        (reeU1'_le_U0 θ hθ)) (h6 h hh s hs)
    · exact fun s hs ↦ reeR7_le_U0 θ hθ (h7 h hh s hs)
  exact hle hu

private lemma conj_mem_of_mul_eq {G : Type*} [Group G] {S : Subgroup G} {a b c : G}
    (hb : b ∈ S) (hc : c ∈ S) (h : a * b = c * b * a) :
    a * b * a⁻¹ ∈ S := by
  rw [h, mul_inv_cancel_right]
  exact S.mul_mem hc hb

private lemma conj_mem_of_comm {G : Type*} [Group G] {S : Subgroup G} {a b : G}
    (hb : b ∈ S) (h : a * b = b * a) :
    a * b * a⁻¹ ∈ S := by
  rw [h, mul_inv_cancel_right]
  exact hb

private lemma conj_inv_mem_of_mul_eq_invol {G : Type*} [Group G] {S : Subgroup G} {a b c : G}
    (ha : a ∈ S) (hc : c ∈ S) (hb2 : b * b = 1) (h : a * b = c * b * a) :
    b * a * b⁻¹ ∈ S := by
  have hbi : b⁻¹ = b := inv_eq_of_mul_eq_one_right hb2
  have hinv : b * a⁻¹ * b⁻¹ ∈ S := by
    have heq : b * a⁻¹ * b⁻¹ = a⁻¹ * c := by
      rw [hbi]
      calc b * a⁻¹ * b = a⁻¹ * (a * b) * a⁻¹ * b := by group
        _ = a⁻¹ * (c * b * a) * a⁻¹ * b := by rw [h]
        _ = a⁻¹ * c * (b * b) := by group
        _ = a⁻¹ * c := by rw [hb2, mul_one]
    rw [heq]
    exact S.mul_mem (S.inv_mem ha) hc
  have : (b * a⁻¹ * b⁻¹)⁻¹ ∈ S := S.inv_mem hinv
  simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc] using this

private lemma reeR0_a_norm_U1' (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) (x : K) :
    ∀ u ∈ reeU1' θ hθ,
      reeRootZero K x 0 (θ x) 0 * u * (reeRootZero K x 0 (θ x) 0)⁻¹ ∈ reeU1' θ hθ := by
  let a := reeRootZero K x 0 (θ x) 0
  have m1 : ∀ t : K, reeRootOne K t (θ t) ∈ reeU1' θ hθ := fun t ↦
    reeUmid_le_U1' θ hθ (reeR1_le_Umid θ hθ ((mem_reeR1_iff θ).mpr ⟨t, rfl⟩))
  have m2 : ∀ c d : K, reeRootTwo K c d (θ c) (θ d) ∈ reeU1' θ hθ := fun c d ↦
    reeUmid_le_U1' θ hθ (reeR2_le_Umid θ hθ ((mem_reeR2_iff θ hθ).mpr ⟨c, d, rfl⟩))
  have m3 : ∀ t : K, reeRootThree K t (θ t) ∈ reeU1' θ hθ := fun t ↦
    reeUmid_le_U1' θ hθ (reeR3_le_Umid θ hθ ((mem_reeR3_iff θ).mpr ⟨t, rfl⟩))
  have m4 : ∀ c d : K, reeRootFour K c d (θ c) (θ d) ∈ reeU1' θ hθ := fun c d ↦
    reeUmid_le_U1' θ hθ (reeR4_le_Umid θ hθ ((mem_reeR4_iff θ hθ).mpr ⟨c, d, rfl⟩))
  have m5 : ∀ t : K, reeRootFive K t (θ t) ∈ reeU1' θ hθ := fun t ↦
    reeUmid_le_U1' θ hθ (reeR5_le_Umid θ hθ ((mem_reeR5_iff θ).mpr ⟨t, rfl⟩))
  have m6 : ∀ c d : K, reeRootSix K c d (θ c) (θ d) ∈ reeU1' θ hθ := fun c d ↦
    reeUmid_le_U1' θ hθ (reeR6_le_Umid θ hθ ((mem_reeR6_iff θ hθ).mpr ⟨c, d, rfl⟩))
  have m7 : ∀ t : K, reeRootSeven K t (θ t) ∈ reeU1' θ hθ := fun t ↦
    Subgroup.mem_sup_right ((mem_reeR7_iff θ).mpr ⟨t, rfl⟩)
  have hle : reeU1' θ hθ ≤ Subgroup.comap (MulAut.conj a).toMonoidHom (reeU1' θ hθ) := by
    refine sup_le (sup_le (sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · intro g hg
      rcases (mem_reeR1_iff θ).mp hg with ⟨y, rfl⟩
      exact conj_mem_of_comm (m1 y) (reeRootZero_a_comm_reeRootOne θ hθ x y)
    · intro g hg
      rcases (mem_reeR2_iff θ hθ).mp hg with ⟨y₁, y₂, rfl⟩
      rw [reeRootTwo_eq_mul_zero y₁ y₂ (θ y₁) (θ y₂)]
      refine Subgroup.mul_mem (Subgroup.comap (MulAut.conj a).toMonoidHom (reeU1' θ hθ)) ?_ ?_
      · exact conj_mem_of_mul_eq (by simpa [map_zero] using m2 y₁ 0) (m1 (x * y₁))
          (reeRootZero_a_mul_reeRootTwo_a θ hθ x y₁)
      · exact conj_mem_of_comm (by simpa [map_zero] using m2 0 y₂)
          (reeRootZero_a_comm_reeRootTwo_b θ hθ x y₂)
    · intro g hg
      rcases (mem_reeR3_iff θ).mp hg with ⟨y, rfl⟩
      exact conj_mem_of_mul_eq (m3 y) (by simpa [map_zero] using m2 0 (x * y))
        (reeRootZero_a_mul_reeRootThree θ hθ x y)
    · intro g hg
      rcases (mem_reeR4_iff θ hθ).mp hg with ⟨y₁, y₂, rfl⟩
      rw [reeRootFour_eq_mul_zero y₁ y₂ (θ y₁) (θ y₂)]
      refine Subgroup.mul_mem (Subgroup.comap (MulAut.conj a).toMonoidHom (reeU1' θ hθ)) ?_ ?_
      · exact conj_mem_of_comm (by simpa [map_zero] using m4 y₁ 0)
          (reeRootZero_a_comm_reeRootFour_a θ hθ x y₁)
      · exact conj_mem_of_comm (by simpa [map_zero] using m4 0 y₂)
          (reeRootZero_a_comm_reeRootFour_b θ hθ x y₂)
    · intro g hg
      rcases (mem_reeR5_iff θ).mp hg with ⟨y, rfl⟩
      exact conj_mem_of_mul_eq (m5 y)
        (Subgroup.mul_mem _ (m3 (θ x * y)) (by simpa [map_zero] using m4 0 (x * θ y)))
        (reeRootZero_a_mul_reeRootFive θ hθ x y)
    · intro g hg
      rcases (mem_reeR6_iff θ hθ).mp hg with ⟨y₁, y₂, rfl⟩
      rw [reeRootSix_eq_mul_zero y₁ y₂ (θ y₁) (θ y₂)]
      refine Subgroup.mul_mem (Subgroup.comap (MulAut.conj a).toMonoidHom (reeU1' θ hθ)) ?_ ?_
      · exact conj_mem_of_mul_eq (by simpa only [map_zero] using m6 y₁ 0)
          (Subgroup.mul_mem _
            (Subgroup.mul_mem _ (by simpa only [map_zero] using m2 (θ x * y₁) 0)
              (m3 (x * θ x * y₁ * θ y₁)))
            (m4 (x * θ y₁) (x * θ x * y₁ ^ 2 * θ y₁)))
          (reeRootZero_a_mul_reeRootSix_a θ hθ x y₁)
      · exact conj_mem_of_mul_eq (by simpa only [map_zero] using m6 0 y₂)
          (Subgroup.mul_mem _
            (Subgroup.mul_mem _
              (by simpa only [map_zero] using m2 0 (x ^ 2 * θ x * y₂))
              (m3 (x * θ x * y₂)))
            (m5 (x * y₂)))
          (reeRootZero_a_mul_reeRootSix_b θ hθ x y₂)
    · intro g hg
      rcases (mem_reeR7_iff θ).mp hg with ⟨y, rfl⟩
      refine conj_mem_of_mul_eq (m7 y) ?_ (reeRootZero_a_mul_reeRootSeven θ hθ x y)
      refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
        (Subgroup.mul_mem _
          (m1 (x ^ 2 * θ x * y))
          (by simpa only [map_zero] using m2 (x * θ x * y) 0))
        (m3 (x ^ 2 * θ x ^ 2 * y * θ y)))
        (by simpa only [map_zero] using m4 0 (x ^ 3 * θ x ^ 2 * y ^ 2 * θ y)))
        (m5 (x ^ 2 * θ x * y * θ y)))
        (m6 (x * y) (x * θ x * y * θ y))
  exact fun u hu ↦ hle hu

private lemma reeR0_b_norm_U1' (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) (x : K) :
    ∀ u ∈ reeU1' θ hθ,
      reeRootZero K 0 x 0 (θ x) * u * (reeRootZero K 0 x 0 (θ x))⁻¹ ∈ reeU1' θ hθ := by
  let a := reeRootZero K 0 x 0 (θ x)
  have m1 : ∀ t : K, reeRootOne K t (θ t) ∈ reeU1' θ hθ := fun t ↦
    reeUmid_le_U1' θ hθ (reeR1_le_Umid θ hθ ((mem_reeR1_iff θ).mpr ⟨t, rfl⟩))
  have m2 : ∀ c d : K, reeRootTwo K c d (θ c) (θ d) ∈ reeU1' θ hθ := fun c d ↦
    reeUmid_le_U1' θ hθ (reeR2_le_Umid θ hθ ((mem_reeR2_iff θ hθ).mpr ⟨c, d, rfl⟩))
  have m3 : ∀ t : K, reeRootThree K t (θ t) ∈ reeU1' θ hθ := fun t ↦
    reeUmid_le_U1' θ hθ (reeR3_le_Umid θ hθ ((mem_reeR3_iff θ).mpr ⟨t, rfl⟩))
  have m4 : ∀ c d : K, reeRootFour K c d (θ c) (θ d) ∈ reeU1' θ hθ := fun c d ↦
    reeUmid_le_U1' θ hθ (reeR4_le_Umid θ hθ ((mem_reeR4_iff θ hθ).mpr ⟨c, d, rfl⟩))
  have m5 : ∀ t : K, reeRootFive K t (θ t) ∈ reeU1' θ hθ := fun t ↦
    reeUmid_le_U1' θ hθ (reeR5_le_Umid θ hθ ((mem_reeR5_iff θ).mpr ⟨t, rfl⟩))
  have m6 : ∀ c d : K, reeRootSix K c d (θ c) (θ d) ∈ reeU1' θ hθ := fun c d ↦
    reeUmid_le_U1' θ hθ (reeR6_le_Umid θ hθ ((mem_reeR6_iff θ hθ).mpr ⟨c, d, rfl⟩))
  have m7 : ∀ t : K, reeRootSeven K t (θ t) ∈ reeU1' θ hθ := fun t ↦
    Subgroup.mem_sup_right ((mem_reeR7_iff θ).mpr ⟨t, rfl⟩)
  have hle : reeU1' θ hθ ≤ Subgroup.comap (MulAut.conj a).toMonoidHom (reeU1' θ hθ) := by
    refine sup_le (sup_le (sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · intro g hg
      rcases (mem_reeR1_iff θ).mp hg with ⟨y, rfl⟩
      exact conj_mem_of_comm (m1 y) (reeRootZero_b_comm_reeRootOne θ hθ x y)
    · intro g hg
      rcases (mem_reeR2_iff θ hθ).mp hg with ⟨y₁, y₂, rfl⟩
      rw [reeRootTwo_eq_mul_zero y₁ y₂ (θ y₁) (θ y₂)]
      refine Subgroup.mul_mem (Subgroup.comap (MulAut.conj a).toMonoidHom (reeU1' θ hθ)) ?_ ?_
      · exact conj_mem_of_comm (by simpa only [map_zero] using m2 y₁ 0)
          (reeRootZero_b_comm_reeRootTwo_a θ hθ x y₁)
      · exact conj_mem_of_comm (by simpa only [map_zero] using m2 0 y₂)
          (reeRootZero_b_comm_reeRootTwo_b θ hθ x y₂)
    · intro g hg
      rcases (mem_reeR3_iff θ).mp hg with ⟨y, rfl⟩
      exact conj_mem_of_comm (m3 y) (reeRootZero_b_comm_reeRootThree θ hθ x y)
    · intro g hg
      rcases (mem_reeR4_iff θ hθ).mp hg with ⟨y₁, y₂, rfl⟩
      rw [reeRootFour_eq_mul_zero y₁ y₂ (θ y₁) (θ y₂)]
      refine Subgroup.mul_mem (Subgroup.comap (MulAut.conj a).toMonoidHom (reeU1' θ hθ)) ?_ ?_
      · exact conj_mem_of_comm (by simpa only [map_zero] using m4 y₁ 0)
          (reeRootZero_b_comm_reeRootFour_a θ hθ x y₁)
      · exact conj_mem_of_comm (by simpa only [map_zero] using m4 0 y₂)
          (reeRootZero_b_comm_reeRootFour_b θ hθ x y₂)
    · intro g hg
      rcases (mem_reeR5_iff θ).mp hg with ⟨y, rfl⟩
      exact conj_mem_of_mul_eq (m5 y) (by simpa only [map_zero] using m2 0 (x * y))
        (reeRootZero_b_mul_reeRootFive θ hθ x y)
    · intro g hg
      rcases (mem_reeR6_iff θ hθ).mp hg with ⟨y₁, y₂, rfl⟩
      rw [reeRootSix_eq_mul_zero y₁ y₂ (θ y₁) (θ y₂)]
      refine Subgroup.mul_mem (Subgroup.comap (MulAut.conj a).toMonoidHom (reeU1' θ hθ)) ?_ ?_
      · exact conj_mem_of_mul_eq (by simpa only [map_zero] using m6 y₁ 0)
          (Subgroup.mul_mem _
            (Subgroup.mul_mem _ (m1 (x * y₁)) (m3 (x * y₁ * θ y₁)))
            (by simpa only [map_zero] using m4 0 (x * y₁ ^ 2 * θ y₁)))
          (reeRootZero_b_mul_reeRootSix_a θ hθ x y₁)
      · exact conj_mem_of_mul_eq (by simpa only [map_zero] using m6 0 y₂)
          (Subgroup.mul_mem _
            (Subgroup.mul_mem _ (by simpa only [map_zero] using m2 0 (θ x * y₂)) (m3 (x * y₂)))
            (by simpa only [map_zero] using m4 0 (x * θ y₂)))
          (reeRootZero_b_mul_reeRootSix_b θ hθ x y₂)
    · intro g hg
      rcases (mem_reeR7_iff θ).mp hg with ⟨y, rfl⟩
      refine conj_mem_of_mul_eq (m7 y) ?_ (reeRootZero_b_mul_reeRootSeven θ hθ x y)
      refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
        (Subgroup.mul_mem _ (m1 (θ x * y))
          (m2 (x * y) (x * θ x * y * θ y)))
        (m3 (x ^ 2 * y * θ y)))
        (by simpa only [map_zero] using m4 (x * θ y) 0))
        (m5 (θ x * y * θ y)))
        (by simpa only [map_zero] using m6 0 (x * y * θ y))
  exact fun u hu ↦ hle hu

private lemma reeR0_norm_U1' (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    ∀ r ∈ reeR0 θ hθ, ∀ u ∈ reeU1' θ hθ, r * u * r⁻¹ ∈ reeU1' θ hθ := by
  rintro _ ⟨a, b, rfl⟩ u hu
  rw [reeRootZero_eq_mul_zero K a b (θ a) (θ b)]
  have h1 := reeR0_b_norm_U1' θ hθ b u hu
  have h2 := reeR0_a_norm_U1' θ hθ a _ h1
  simpa only [_root_.mul_inv_rev, mul_assoc] using h2

private lemma reeR7_norm_U2' (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    ∀ r ∈ reeR7 θ, ∀ u ∈ reeU2' θ hθ, r * u * r⁻¹ ∈ reeU2' θ hθ := by
  rintro _ ⟨y, rfl⟩
  let b := reeRootSeven K y (θ y)
  have hb2 : b * b = 1 := by
    simpa only [b, reeRootSeven_inv] using inv_mul_cancel b
  have m0 : ∀ c d : K, reeRootZero K c d (θ c) (θ d) ∈ reeU2' θ hθ := fun c d ↦
    Subgroup.mem_sup_left ((mem_reeR0_iff θ hθ).mpr ⟨c, d, rfl⟩)
  have m1 : ∀ t : K, reeRootOne K t (θ t) ∈ reeU2' θ hθ := fun t ↦
    reeUmid_le_U2' θ hθ (reeR1_le_Umid θ hθ ((mem_reeR1_iff θ).mpr ⟨t, rfl⟩))
  have m2 : ∀ c d : K, reeRootTwo K c d (θ c) (θ d) ∈ reeU2' θ hθ := fun c d ↦
    reeUmid_le_U2' θ hθ (reeR2_le_Umid θ hθ ((mem_reeR2_iff θ hθ).mpr ⟨c, d, rfl⟩))
  have m3 : ∀ t : K, reeRootThree K t (θ t) ∈ reeU2' θ hθ := fun t ↦
    reeUmid_le_U2' θ hθ (reeR3_le_Umid θ hθ ((mem_reeR3_iff θ).mpr ⟨t, rfl⟩))
  have m4 : ∀ c d : K, reeRootFour K c d (θ c) (θ d) ∈ reeU2' θ hθ := fun c d ↦
    reeUmid_le_U2' θ hθ (reeR4_le_Umid θ hθ ((mem_reeR4_iff θ hθ).mpr ⟨c, d, rfl⟩))
  have m5 : ∀ t : K, reeRootFive K t (θ t) ∈ reeU2' θ hθ := fun t ↦
    reeUmid_le_U2' θ hθ (reeR5_le_Umid θ hθ ((mem_reeR5_iff θ).mpr ⟨t, rfl⟩))
  have m6 : ∀ c d : K, reeRootSix K c d (θ c) (θ d) ∈ reeU2' θ hθ := fun c d ↦
    reeUmid_le_U2' θ hθ (reeR6_le_Umid θ hθ ((mem_reeR6_iff θ hθ).mpr ⟨c, d, rfl⟩))
  have hle : reeU2' θ hθ ≤ Subgroup.comap (MulAut.conj b).toMonoidHom (reeU2' θ hθ) := by
    refine sup_le ?_ (sup_le (sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_) ?_)
    · intro g hg
      rcases (mem_reeR0_iff θ hθ).mp hg with ⟨x₁, x₂, rfl⟩
      rw [reeRootZero_eq_mul_zero K x₁ x₂ (θ x₁) (θ x₂)]
      refine Subgroup.mul_mem (Subgroup.comap (MulAut.conj b).toMonoidHom (reeU2' θ hθ)) ?_ ?_
      · refine conj_inv_mem_of_mul_eq_invol (by simpa only [map_zero] using m0 x₁ 0) ?_ hb2
          (reeRootZero_a_mul_reeRootSeven θ hθ x₁ y)
        refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
          (Subgroup.mul_mem _
            (m1 (x₁ ^ 2 * θ x₁ * y))
            (by simpa only [map_zero] using m2 (x₁ * θ x₁ * y) 0))
          (m3 (x₁ ^ 2 * θ x₁ ^ 2 * y * θ y)))
          (by simpa only [map_zero] using m4 0 (x₁ ^ 3 * θ x₁ ^ 2 * y ^ 2 * θ y)))
          (m5 (x₁ ^ 2 * θ x₁ * y * θ y)))
          (m6 (x₁ * y) (x₁ * θ x₁ * y * θ y))
      · refine conj_inv_mem_of_mul_eq_invol (by simpa only [map_zero] using m0 0 x₂) ?_ hb2
          (reeRootZero_b_mul_reeRootSeven θ hθ x₂ y)
        refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
          (Subgroup.mul_mem _ (m1 (θ x₂ * y))
            (m2 (x₂ * y) (x₂ * θ x₂ * y * θ y)))
          (m3 (x₂ ^ 2 * y * θ y)))
          (by simpa only [map_zero] using m4 (x₂ * θ y) 0))
          (m5 (θ x₂ * y * θ y)))
          (by simpa [map_zero] using m6 0 (x₂ * y * θ y))
    · intro g hg
      rcases (mem_reeR1_iff θ).mp hg with ⟨x, rfl⟩
      exact conj_inv_mem_of_mul_eq_invol (m1 x)
        (Subgroup.mul_mem _ (m3 (θ x * y)) (m5 (x * θ y))) hb2
        (reeRootOne_mul_reeRootSeven θ hθ x y)
    · intro g hg
      rcases (mem_reeR2_iff θ hθ).mp hg with ⟨x₁, x₂, rfl⟩
      rw [reeRootTwo_eq_mul_zero x₁ x₂ (θ x₁) (θ x₂)]
      refine Subgroup.mul_mem (Subgroup.comap (MulAut.conj b).toMonoidHom (reeU2' θ hθ)) ?_ ?_
      · exact conj_inv_mem_of_mul_eq_invol (by simpa [map_zero] using m2 x₁ 0)
          (Subgroup.mul_mem _ (m5 (θ x₁ * y)) (by simpa [map_zero] using m6 0 (x₁ * θ y))) hb2
          (reeRootTwo_a_mul_reeRootSeven θ hθ x₁ y)
      · exact conj_inv_mem_of_mul_eq_invol (by simpa [map_zero] using m2 0 x₂)
          (by simpa [map_zero] using m4 0 (x₂ * y)) hb2
          (reeRootTwo_b_mul_reeRootSeven θ hθ x₂ y)
    · intro g hg
      rcases (mem_reeR3_iff θ).mp hg with ⟨x, rfl⟩
      exact conj_mem_of_comm (m3 x) (reeRootThree_comm_reeRootSeven θ hθ x y).symm
    · intro g hg
      rcases (mem_reeR4_iff θ hθ).mp hg with ⟨x₁, x₂, rfl⟩
      rw [reeRootFour_eq_mul_zero x₁ x₂ (θ x₁) (θ x₂)]
      refine Subgroup.mul_mem (Subgroup.comap (MulAut.conj b).toMonoidHom (reeU2' θ hθ)) ?_ ?_
      · exact conj_inv_mem_of_mul_eq_invol (by simpa [map_zero] using m4 x₁ 0)
          (by simpa [map_zero] using m6 0 (x₁ * y)) hb2
          (reeRootFour_a_mul_reeRootSeven θ hθ x₁ y)
      · exact conj_mem_of_comm (by simpa [map_zero] using m4 0 x₂)
          (reeRootFour_b_comm_reeRootSeven θ hθ x₂ y).symm
    · intro g hg
      rcases (mem_reeR5_iff θ).mp hg with ⟨x, rfl⟩
      exact conj_mem_of_comm (m5 x) (reeRootFive_comm_reeRootSeven θ hθ x y).symm
    · intro g hg
      rcases (mem_reeR6_iff θ hθ).mp hg with ⟨x₁, x₂, rfl⟩
      rw [reeRootSix_eq_mul_zero x₁ x₂ (θ x₁) (θ x₂)]
      refine Subgroup.mul_mem (Subgroup.comap (MulAut.conj b).toMonoidHom (reeU2' θ hθ)) ?_ ?_
      · exact conj_mem_of_comm (by simpa [map_zero] using m6 x₁ 0)
          (reeRootSix_a_comm_reeRootSeven θ hθ x₁ y).symm
      · exact conj_mem_of_comm (by simpa [map_zero] using m6 0 x₂)
          (reeRootSix_b_comm_reeRootSeven θ hθ x₂ y).symm
  exact fun u hu ↦ hle hu

private lemma reeU1'_conj_n1 (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    ∀ u ∈ reeU1' θ hθ, (reeWeylOne K)⁻¹ * u * reeWeylOne K ∈ reeU0 θ hθ := by
  have hw := reeWeylOne_mul_self K
  have hwi := reeWeylOne_inv K
  have hle : reeU1' θ hθ ≤
      Subgroup.comap (MulAut.conj (reeWeylOne K)⁻¹).toMonoidHom (reeU0 θ hθ) := by
    refine sup_le (sup_le (sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_) ?_) ?_
    · intro g hg
      rcases (mem_reeR1_iff θ).mp hg with ⟨t, rfl⟩
      refine reeR7_le_U0 θ hθ ((mem_reeR7_iff θ).mpr ⟨t, ?_⟩)
      change (reeWeylOne K)⁻¹ * reeRootOne K t (θ t) * reeWeylOne K = reeRootSeven K t (θ t)
      rw [hwi, reeRootOne_def]
      calc reeWeylOne K * (reeWeylOne K * reeRootSeven K t (θ t) * reeWeylOne K) * reeWeylOne K
          = (reeWeylOne K * reeWeylOne K) * reeRootSeven K t (θ t) *
              (reeWeylOne K * reeWeylOne K) := by group
        _ = reeRootSeven K t (θ t) := by rw [hw]; group
    · intro g hg
      rcases (mem_reeR2_iff θ hθ).mp hg with ⟨a, b, rfl⟩
      refine (reeR6_le_Umid θ hθ |>.trans (reeUmid_le_U1' θ hθ) |>.trans (reeU1'_le_U0 θ hθ))
        ((mem_reeR6_iff θ hθ).mpr ⟨a, b, ?_⟩)
      change (reeWeylOne K)⁻¹ * reeRootTwo K a b (θ a) (θ b) * reeWeylOne K =
        reeRootSix K a b (θ a) (θ b)
      rw [hwi, reeRootTwo_def]
      calc reeWeylOne K * (reeWeylOne K * reeRootSix K a b (θ a) (θ b) * reeWeylOne K) *
            reeWeylOne K
          = (reeWeylOne K * reeWeylOne K) * reeRootSix K a b (θ a) (θ b) *
              (reeWeylOne K * reeWeylOne K) := by group
        _ = reeRootSix K a b (θ a) (θ b) := by rw [hw]; group
    · intro g hg
      rcases (mem_reeR3_iff θ).mp hg with ⟨t, rfl⟩
      refine (reeR5_le_Umid θ hθ |>.trans (reeUmid_le_U1' θ hθ) |>.trans (reeU1'_le_U0 θ hθ))
        ((mem_reeR5_iff θ).mpr ⟨t, ?_⟩)
      change (reeWeylOne K)⁻¹ * reeRootThree K t (θ t) * reeWeylOne K = reeRootFive K t (θ t)
      rw [hwi, reeRootThree_def]
      calc reeWeylOne K * (reeWeylOne K * reeRootFive K t (θ t) * reeWeylOne K) * reeWeylOne K
          = (reeWeylOne K * reeWeylOne K) * reeRootFive K t (θ t) *
              (reeWeylOne K * reeWeylOne K) := by group
        _ = reeRootFive K t (θ t) := by rw [hw]; group
    · intro g hg
      rcases (mem_reeR4_iff θ hθ).mp hg with ⟨a, b, rfl⟩
      refine (reeR4_le_Umid θ hθ |>.trans (reeUmid_le_U1' θ hθ) |>.trans (reeU1'_le_U0 θ hθ))
        ((mem_reeR4_iff θ hθ).mpr ⟨a, b, ?_⟩)
      change (reeWeylOne K)⁻¹ * reeRootFour K a b (θ a) (θ b) * reeWeylOne K =
        reeRootFour K a b (θ a) (θ b)
      rw [hwi, reeWeylOne_conj_reeRootFour]
    · intro g hg
      rcases (mem_reeR5_iff θ).mp hg with ⟨t, rfl⟩
      refine (reeR3_le_Umid θ hθ |>.trans (reeUmid_le_U1' θ hθ) |>.trans (reeU1'_le_U0 θ hθ))
        ((mem_reeR3_iff θ).mpr ⟨t, ?_⟩)
      change (reeWeylOne K)⁻¹ * reeRootFive K t (θ t) * reeWeylOne K = reeRootThree K t (θ t)
      rw [hwi, reeRootThree_def]
    · intro g hg
      rcases (mem_reeR6_iff θ hθ).mp hg with ⟨a, b, rfl⟩
      refine (reeR2_le_Umid θ hθ |>.trans (reeUmid_le_U1' θ hθ) |>.trans (reeU1'_le_U0 θ hθ))
        ((mem_reeR2_iff θ hθ).mpr ⟨a, b, ?_⟩)
      change (reeWeylOne K)⁻¹ * reeRootSix K a b (θ a) (θ b) * reeWeylOne K =
        reeRootTwo K a b (θ a) (θ b)
      rw [hwi, reeRootTwo_def]
    · intro g hg
      rcases (mem_reeR7_iff θ).mp hg with ⟨t, rfl⟩
      refine (reeR1_le_Umid θ hθ |>.trans (reeUmid_le_U1' θ hθ) |>.trans (reeU1'_le_U0 θ hθ))
        ((mem_reeR1_iff θ).mpr ⟨t, ?_⟩)
      change (reeWeylOne K)⁻¹ * reeRootSeven K t (θ t) * reeWeylOne K = reeRootOne K t (θ t)
      rw [hwi, reeRootOne_def]
  exact fun u hu ↦ by
    simpa only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] using
      hle hu

private lemma reeU2'_conj_n2 (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    ∀ u ∈ reeU2' θ hθ, (reeWeylTwo K)⁻¹ * u * reeWeylTwo K ∈ reeU0 θ hθ := by
  have hw := reeWeylTwo_mul_self K
  have hwi := reeWeylTwo_inv K
  have hle : reeU2' θ hθ ≤
      Subgroup.comap (MulAut.conj (reeWeylTwo K)⁻¹).toMonoidHom (reeU0 θ hθ) := by
    refine sup_le ?_ (sup_le (sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_) ?_)
    · intro g hg
      rcases (mem_reeR0_iff θ hθ).mp hg with ⟨a, b, rfl⟩
      refine (reeR6_le_Umid θ hθ |>.trans (reeUmid_le_U1' θ hθ) |>.trans (reeU1'_le_U0 θ hθ))
        ((mem_reeR6_iff θ hθ).mpr ⟨a, b, ?_⟩)
      change (reeWeylTwo K)⁻¹ * reeRootZero K a b (θ a) (θ b) * reeWeylTwo K =
        reeRootSix K a b (θ a) (θ b)
      rw [hwi, reeRootSix_def]
    · intro g hg
      rcases (mem_reeR1_iff θ).mp hg with ⟨t, rfl⟩
      refine (reeR5_le_Umid θ hθ |>.trans (reeUmid_le_U1' θ hθ) |>.trans (reeU1'_le_U0 θ hθ))
        ((mem_reeR5_iff θ).mpr ⟨t, ?_⟩)
      change (reeWeylTwo K)⁻¹ * reeRootOne K t (θ t) * reeWeylTwo K = reeRootFive K t (θ t)
      rw [hwi, reeRootFive_def]
    · intro g hg
      rcases (mem_reeR2_iff θ hθ).mp hg with ⟨a, b, rfl⟩
      refine (reeR4_le_Umid θ hθ |>.trans (reeUmid_le_U1' θ hθ) |>.trans (reeU1'_le_U0 θ hθ))
        ((mem_reeR4_iff θ hθ).mpr ⟨a, b, ?_⟩)
      change (reeWeylTwo K)⁻¹ * reeRootTwo K a b (θ a) (θ b) * reeWeylTwo K =
        reeRootFour K a b (θ a) (θ b)
      rw [hwi, reeRootFour_def]
    · intro g hg
      rcases (mem_reeR3_iff θ).mp hg with ⟨t, rfl⟩
      refine (reeR3_le_Umid θ hθ |>.trans (reeUmid_le_U1' θ hθ) |>.trans (reeU1'_le_U0 θ hθ))
        ((mem_reeR3_iff θ).mpr ⟨t, ?_⟩)
      change (reeWeylTwo K)⁻¹ * reeRootThree K t (θ t) * reeWeylTwo K = reeRootThree K t (θ t)
      rw [hwi, reeWeylTwo_conj_reeRootThree]
    · intro g hg
      rcases (mem_reeR4_iff θ hθ).mp hg with ⟨a, b, rfl⟩
      refine (reeR2_le_Umid θ hθ |>.trans (reeUmid_le_U1' θ hθ) |>.trans (reeU1'_le_U0 θ hθ))
        ((mem_reeR2_iff θ hθ).mpr ⟨a, b, ?_⟩)
      change (reeWeylTwo K)⁻¹ * reeRootFour K a b (θ a) (θ b) * reeWeylTwo K =
        reeRootTwo K a b (θ a) (θ b)
      rw [hwi, reeRootFour_def]
      calc reeWeylTwo K * (reeWeylTwo K * reeRootTwo K a b (θ a) (θ b) * reeWeylTwo K) *
            reeWeylTwo K
          = (reeWeylTwo K * reeWeylTwo K) * reeRootTwo K a b (θ a) (θ b) *
              (reeWeylTwo K * reeWeylTwo K) := by group
        _ = reeRootTwo K a b (θ a) (θ b) := by rw [hw]; group
    · intro g hg
      rcases (mem_reeR5_iff θ).mp hg with ⟨t, rfl⟩
      refine (reeR1_le_Umid θ hθ |>.trans (reeUmid_le_U1' θ hθ) |>.trans (reeU1'_le_U0 θ hθ))
        ((mem_reeR1_iff θ).mpr ⟨t, ?_⟩)
      change (reeWeylTwo K)⁻¹ * reeRootFive K t (θ t) * reeWeylTwo K = reeRootOne K t (θ t)
      rw [hwi, reeRootFive_def]
      calc reeWeylTwo K * (reeWeylTwo K * reeRootOne K t (θ t) * reeWeylTwo K) * reeWeylTwo K
          = (reeWeylTwo K * reeWeylTwo K) * reeRootOne K t (θ t) *
              (reeWeylTwo K * reeWeylTwo K) := by group
        _ = reeRootOne K t (θ t) := by rw [hw]; group
    · intro g hg
      rcases (mem_reeR6_iff θ hθ).mp hg with ⟨a, b, rfl⟩
      refine reeR0_le_U0 θ hθ ((mem_reeR0_iff θ hθ).mpr ⟨a, b, ?_⟩)
      change (reeWeylTwo K)⁻¹ * reeRootSix K a b (θ a) (θ b) * reeWeylTwo K =
        reeRootZero K a b (θ a) (θ b)
      rw [hwi, reeRootSix_def]
      calc reeWeylTwo K * (reeWeylTwo K * reeRootZero K a b (θ a) (θ b) * reeWeylTwo K) *
            reeWeylTwo K
          = (reeWeylTwo K * reeWeylTwo K) * reeRootZero K a b (θ a) (θ b) *
              (reeWeylTwo K * reeWeylTwo K) := by group
        _ = reeRootZero K a b (θ a) (θ b) := by rw [hw]; group
  exact fun u hu ↦ by
    simpa only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] using
      hle hu

private lemma reeR0_pos_conj (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2)
    {k : ℕ} (hk : k < 8) {u : points K} (hu : u ∈ reeR0 θ hθ) :
    (alternatingLeft (reeWeylTwo K) (reeWeylOne K) k)⁻¹ * u *
      alternatingLeft (reeWeylTwo K) (reeWeylOne K) k ∈ reeU0 θ hθ := by
  rcases (mem_reeR0_iff θ hθ).mp hu with ⟨a, b, rfl⟩
  let n₁ := reeWeylOne K
  let n₂ := reeWeylTwo K
  have h1 : n₁⁻¹ = n₁ := reeWeylOne_inv K
  have h2 : n₂⁻¹ = n₂ := reeWeylTwo_inv K
  have h1sq : n₁ * n₁ = 1 := reeWeylOne_mul_self K
  have h2sq : n₂ * n₂ = 1 := reeWeylTwo_mul_self K
  have m0 : reeRootZero K a b (θ a) (θ b) ∈ reeU0 θ hθ :=
    reeR0_le_U0 θ hθ ((mem_reeR0_iff θ hθ).mpr ⟨a, b, rfl⟩)
  have m6 : reeRootSix K a b (θ a) (θ b) ∈ reeU0 θ hθ :=
    (reeR6_le_Umid θ hθ |>.trans (reeUmid_le_U1' θ hθ) |>.trans (reeU1'_le_U0 θ hθ))
      ((mem_reeR6_iff θ hθ).mpr ⟨a, b, rfl⟩)
  have m2 : reeRootTwo K a b (θ a) (θ b) ∈ reeU0 θ hθ :=
    (reeR2_le_Umid θ hθ |>.trans (reeUmid_le_U1' θ hθ) |>.trans (reeU1'_le_U0 θ hθ))
      ((mem_reeR2_iff θ hθ).mpr ⟨a, b, rfl⟩)
  have m4 : reeRootFour K a b (θ a) (θ b) ∈ reeU0 θ hθ :=
    (reeR4_le_Umid θ hθ |>.trans (reeUmid_le_U1' θ hθ) |>.trans (reeU1'_le_U0 θ hθ))
      ((mem_reeR4_iff θ hθ).mpr ⟨a, b, rfl⟩)
  have e6 : n₂ * reeRootZero K a b (θ a) (θ b) * n₂ = reeRootSix K a b (θ a) (θ b) :=
    (reeRootSix_def K a b (θ a) (θ b)).symm
  have e2 : n₁ * reeRootSix K a b (θ a) (θ b) * n₁ = reeRootTwo K a b (θ a) (θ b) :=
    (reeRootTwo_def K a b (θ a) (θ b)).symm
  have e4 : n₂ * reeRootTwo K a b (θ a) (θ b) * n₂ = reeRootFour K a b (θ a) (θ b) :=
    (reeRootFour_def K a b (θ a) (θ b)).symm
  have e4s : n₁ * reeRootFour K a b (θ a) (θ b) * n₁ = reeRootFour K a b (θ a) (θ b) :=
    reeWeylOne_conj_reeRootFour K a b (θ a) (θ b)
  have e2b : n₂ * reeRootFour K a b (θ a) (θ b) * n₂ = reeRootTwo K a b (θ a) (θ b) := by
    rw [← e4]
    calc n₂ * (n₂ * reeRootTwo K a b (θ a) (θ b) * n₂) * n₂
        = (n₂ * n₂) * reeRootTwo K a b (θ a) (θ b) * (n₂ * n₂) := by group
      _ = reeRootTwo K a b (θ a) (θ b) := by rw [h2sq]; group
  have e6b : n₁ * reeRootTwo K a b (θ a) (θ b) * n₁ = reeRootSix K a b (θ a) (θ b) := by
    rw [← e2]
    calc n₁ * (n₁ * reeRootSix K a b (θ a) (θ b) * n₁) * n₁
        = (n₁ * n₁) * reeRootSix K a b (θ a) (θ b) * (n₁ * n₁) := by group
      _ = reeRootSix K a b (θ a) (θ b) := by rw [h1sq]; group
  have e0b : n₂ * reeRootSix K a b (θ a) (θ b) * n₂ = reeRootZero K a b (θ a) (θ b) := by
    rw [← e6]
    calc n₂ * (n₂ * reeRootZero K a b (θ a) (θ b) * n₂) * n₂
        = (n₂ * n₂) * reeRootZero K a b (θ a) (θ b) * (n₂ * n₂) := by group
      _ = reeRootZero K a b (θ a) (θ b) := by rw [h2sq]; group
  interval_cases k
  · simpa [alternatingLeft_zero] using m0
  · change (n₂ * 1)⁻¹ * reeRootZero K a b (θ a) (θ b) * (n₂ * 1) ∈ reeU0 θ hθ
    simpa [mul_one, h2, e6] using m6
  · change (n₂ * (n₁ * 1))⁻¹ * reeRootZero K a b (θ a) (θ b) * (n₂ * (n₁ * 1)) ∈ reeU0 θ hθ
    have hstep : (n₂ * (n₁ * 1))⁻¹ * reeRootZero K a b (θ a) (θ b) * (n₂ * (n₁ * 1)) =
        n₁ * (n₂ * reeRootZero K a b (θ a) (θ b) * n₂) * n₁ := by
      simp only [mul_one, _root_.mul_inv_rev, h1, h2, mul_assoc]
    rw [hstep, e6, e2]; exact m2
  · change (n₂ * (n₁ * (n₂ * 1)))⁻¹ * reeRootZero K a b (θ a) (θ b) *
        (n₂ * (n₁ * (n₂ * 1))) ∈ reeU0 θ hθ
    have hstep : (n₂ * (n₁ * (n₂ * 1)))⁻¹ * reeRootZero K a b (θ a) (θ b) *
          (n₂ * (n₁ * (n₂ * 1))) =
        n₂ * (n₁ * (n₂ * reeRootZero K a b (θ a) (θ b) * n₂) * n₁) * n₂ := by
      simp only [mul_one, _root_.mul_inv_rev, h1, h2, mul_assoc]
    rw [hstep, e6, e2, e4]; exact m4
  · change (n₂ * (n₁ * (n₂ * (n₁ * 1))))⁻¹ * reeRootZero K a b (θ a) (θ b) *
        (n₂ * (n₁ * (n₂ * (n₁ * 1)))) ∈ reeU0 θ hθ
    have hstep : (n₂ * (n₁ * (n₂ * (n₁ * 1))))⁻¹ * reeRootZero K a b (θ a) (θ b) *
          (n₂ * (n₁ * (n₂ * (n₁ * 1)))) =
        n₁ * (n₂ * (n₁ * (n₂ * reeRootZero K a b (θ a) (θ b) * n₂) * n₁) * n₂) * n₁ := by
      simp only [mul_one, _root_.mul_inv_rev, h1, h2, mul_assoc]
    rw [hstep, e6, e2, e4, e4s]; exact m4
  · change (n₂ * (n₁ * (n₂ * (n₁ * (n₂ * 1)))))⁻¹ * reeRootZero K a b (θ a) (θ b) *
        (n₂ * (n₁ * (n₂ * (n₁ * (n₂ * 1))))) ∈ reeU0 θ hθ
    have hstep : (n₂ * (n₁ * (n₂ * (n₁ * (n₂ * 1)))))⁻¹ * reeRootZero K a b (θ a) (θ b) *
          (n₂ * (n₁ * (n₂ * (n₁ * (n₂ * 1))))) =
        n₂ * (n₁ * (n₂ * (n₁ * (n₂ * reeRootZero K a b (θ a) (θ b) * n₂) * n₁) * n₂) *
          n₁) * n₂ := by
      simp only [mul_one, _root_.mul_inv_rev, h1, h2, mul_assoc]
    rw [hstep, e6, e2, e4, e4s, e2b]; exact m2
  · change (n₂ * (n₁ * (n₂ * (n₁ * (n₂ * (n₁ * 1))))))⁻¹ * reeRootZero K a b (θ a) (θ b) *
        (n₂ * (n₁ * (n₂ * (n₁ * (n₂ * (n₁ * 1)))))) ∈ reeU0 θ hθ
    have hstep : (n₂ * (n₁ * (n₂ * (n₁ * (n₂ * (n₁ * 1))))))⁻¹ * reeRootZero K a b (θ a) (θ b) *
          (n₂ * (n₁ * (n₂ * (n₁ * (n₂ * (n₁ * 1)))))) =
        n₁ * (n₂ * (n₁ * (n₂ * (n₁ * (n₂ * reeRootZero K a b (θ a) (θ b) * n₂) * n₁) * n₂) *
          n₁) * n₂) * n₁ := by
      simp only [mul_one, _root_.mul_inv_rev, h1, h2, mul_assoc]
    rw [hstep, e6, e2, e4, e4s, e2b, e6b]; exact m6
  · change (n₂ * (n₁ * (n₂ * (n₁ * (n₂ * (n₁ * (n₂ * 1)))))))⁻¹ *
        reeRootZero K a b (θ a) (θ b) *
        (n₂ * (n₁ * (n₂ * (n₁ * (n₂ * (n₁ * (n₂ * 1))))))) ∈ reeU0 θ hθ
    have hstep : (n₂ * (n₁ * (n₂ * (n₁ * (n₂ * (n₁ * (n₂ * 1)))))))⁻¹ *
          reeRootZero K a b (θ a) (θ b) *
          (n₂ * (n₁ * (n₂ * (n₁ * (n₂ * (n₁ * (n₂ * 1))))))) =
        n₂ * (n₁ * (n₂ * (n₁ * (n₂ * (n₁ * (n₂ * reeRootZero K a b (θ a) (θ b) * n₂) * n₁) *
          n₂) * n₁) * n₂) * n₁) * n₂ := by
      simp only [mul_one, _root_.mul_inv_rev, h1, h2, mul_assoc]
    rw [hstep, e6, e2, e4, e4s, e2b, e6b, e0b]; exact m0

private lemma reeR7_pos_conj (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2)
    {k : ℕ} (hk : k < 8) {u : points K} (hu : u ∈ reeR7 θ) :
    (alternatingLeft (reeWeylOne K) (reeWeylTwo K) k)⁻¹ * u *
      alternatingLeft (reeWeylOne K) (reeWeylTwo K) k ∈ reeU0 θ hθ := by
  rcases (mem_reeR7_iff θ).mp hu with ⟨t, rfl⟩
  let n₁ := reeWeylOne K
  let n₂ := reeWeylTwo K
  have h1 : n₁⁻¹ = n₁ := reeWeylOne_inv K
  have h2 : n₂⁻¹ = n₂ := reeWeylTwo_inv K
  have h1sq : n₁ * n₁ = 1 := reeWeylOne_mul_self K
  have h2sq : n₂ * n₂ = 1 := reeWeylTwo_mul_self K
  have m7 : reeRootSeven K t (θ t) ∈ reeU0 θ hθ :=
    reeR7_le_U0 θ hθ ((mem_reeR7_iff θ).mpr ⟨t, rfl⟩)
  have m1 : reeRootOne K t (θ t) ∈ reeU0 θ hθ :=
    (reeR1_le_Umid θ hθ |>.trans (reeUmid_le_U1' θ hθ) |>.trans (reeU1'_le_U0 θ hθ))
      ((mem_reeR1_iff θ).mpr ⟨t, rfl⟩)
  have m5 : reeRootFive K t (θ t) ∈ reeU0 θ hθ :=
    (reeR5_le_Umid θ hθ |>.trans (reeUmid_le_U1' θ hθ) |>.trans (reeU1'_le_U0 θ hθ))
      ((mem_reeR5_iff θ).mpr ⟨t, rfl⟩)
  have m3 : reeRootThree K t (θ t) ∈ reeU0 θ hθ :=
    (reeR3_le_Umid θ hθ |>.trans (reeUmid_le_U1' θ hθ) |>.trans (reeU1'_le_U0 θ hθ))
      ((mem_reeR3_iff θ).mpr ⟨t, rfl⟩)
  have e1 : n₁ * reeRootSeven K t (θ t) * n₁ = reeRootOne K t (θ t) :=
    (reeRootOne_def K t (θ t)).symm
  have e5 : n₂ * reeRootOne K t (θ t) * n₂ = reeRootFive K t (θ t) :=
    (reeRootFive_def K t (θ t)).symm
  have e3 : n₁ * reeRootFive K t (θ t) * n₁ = reeRootThree K t (θ t) :=
    (reeRootThree_def K t (θ t)).symm
  have e3s : n₂ * reeRootThree K t (θ t) * n₂ = reeRootThree K t (θ t) :=
    reeWeylTwo_conj_reeRootThree K t (θ t)
  have e5b : n₁ * reeRootThree K t (θ t) * n₁ = reeRootFive K t (θ t) := by
    rw [← e3]
    calc n₁ * (n₁ * reeRootFive K t (θ t) * n₁) * n₁
        = (n₁ * n₁) * reeRootFive K t (θ t) * (n₁ * n₁) := by group
      _ = reeRootFive K t (θ t) := by rw [h1sq]; group
  have e1b : n₂ * reeRootFive K t (θ t) * n₂ = reeRootOne K t (θ t) := by
    rw [← e5]
    calc n₂ * (n₂ * reeRootOne K t (θ t) * n₂) * n₂
        = (n₂ * n₂) * reeRootOne K t (θ t) * (n₂ * n₂) := by group
      _ = reeRootOne K t (θ t) := by rw [h2sq]; group
  have e7b : n₁ * reeRootOne K t (θ t) * n₁ = reeRootSeven K t (θ t) := by
    rw [← e1]
    calc n₁ * (n₁ * reeRootSeven K t (θ t) * n₁) * n₁
        = (n₁ * n₁) * reeRootSeven K t (θ t) * (n₁ * n₁) := by group
      _ = reeRootSeven K t (θ t) := by rw [h1sq]; group
  interval_cases k
  · simpa [alternatingLeft_zero] using m7
  · change (n₁ * 1)⁻¹ * reeRootSeven K t (θ t) * (n₁ * 1) ∈ reeU0 θ hθ
    simpa [mul_one, h1, e1] using m1
  · change (n₁ * (n₂ * 1))⁻¹ * reeRootSeven K t (θ t) * (n₁ * (n₂ * 1)) ∈ reeU0 θ hθ
    have hstep : (n₁ * (n₂ * 1))⁻¹ * reeRootSeven K t (θ t) * (n₁ * (n₂ * 1)) =
        n₂ * (n₁ * reeRootSeven K t (θ t) * n₁) * n₂ := by
      simp only [mul_one, _root_.mul_inv_rev, h1, h2, mul_assoc]
    rw [hstep, e1, e5]; exact m5
  · change (n₁ * (n₂ * (n₁ * 1)))⁻¹ * reeRootSeven K t (θ t) *
        (n₁ * (n₂ * (n₁ * 1))) ∈ reeU0 θ hθ
    have hstep : (n₁ * (n₂ * (n₁ * 1)))⁻¹ * reeRootSeven K t (θ t) *
          (n₁ * (n₂ * (n₁ * 1))) =
        n₁ * (n₂ * (n₁ * reeRootSeven K t (θ t) * n₁) * n₂) * n₁ := by
      simp only [mul_one, _root_.mul_inv_rev, h1, h2, mul_assoc]
    rw [hstep, e1, e5, e3]; exact m3
  · change (n₁ * (n₂ * (n₁ * (n₂ * 1))))⁻¹ * reeRootSeven K t (θ t) *
        (n₁ * (n₂ * (n₁ * (n₂ * 1)))) ∈ reeU0 θ hθ
    have hstep : (n₁ * (n₂ * (n₁ * (n₂ * 1))))⁻¹ * reeRootSeven K t (θ t) *
          (n₁ * (n₂ * (n₁ * (n₂ * 1)))) =
        n₂ * (n₁ * (n₂ * (n₁ * reeRootSeven K t (θ t) * n₁) * n₂) * n₁) * n₂ := by
      simp only [mul_one, _root_.mul_inv_rev, h1, h2, mul_assoc]
    rw [hstep, e1, e5, e3, e3s]; exact m3
  · change (n₁ * (n₂ * (n₁ * (n₂ * (n₁ * 1)))))⁻¹ * reeRootSeven K t (θ t) *
        (n₁ * (n₂ * (n₁ * (n₂ * (n₁ * 1))))) ∈ reeU0 θ hθ
    have hstep : (n₁ * (n₂ * (n₁ * (n₂ * (n₁ * 1)))))⁻¹ * reeRootSeven K t (θ t) *
          (n₁ * (n₂ * (n₁ * (n₂ * (n₁ * 1))))) =
        n₁ * (n₂ * (n₁ * (n₂ * (n₁ * reeRootSeven K t (θ t) * n₁) * n₂) * n₁) * n₂) * n₁ := by
      simp only [mul_one, _root_.mul_inv_rev, h1, h2, mul_assoc]
    rw [hstep, e1, e5, e3, e3s, e5b]; exact m5
  · change (n₁ * (n₂ * (n₁ * (n₂ * (n₁ * (n₂ * 1))))))⁻¹ * reeRootSeven K t (θ t) *
        (n₁ * (n₂ * (n₁ * (n₂ * (n₁ * (n₂ * 1)))))) ∈ reeU0 θ hθ
    have hstep : (n₁ * (n₂ * (n₁ * (n₂ * (n₁ * (n₂ * 1))))))⁻¹ * reeRootSeven K t (θ t) *
          (n₁ * (n₂ * (n₁ * (n₂ * (n₁ * (n₂ * 1)))))) =
        n₂ * (n₁ * (n₂ * (n₁ * (n₂ * (n₁ * reeRootSeven K t (θ t) * n₁) * n₂) * n₁) *
          n₂) * n₁) * n₂ := by
      simp only [mul_one, _root_.mul_inv_rev, h1, h2, mul_assoc]
    rw [hstep, e1, e5, e3, e3s, e5b, e1b]; exact m1
  · change (n₁ * (n₂ * (n₁ * (n₂ * (n₁ * (n₂ * (n₁ * 1)))))))⁻¹ *
        reeRootSeven K t (θ t) *
        (n₁ * (n₂ * (n₁ * (n₂ * (n₁ * (n₂ * (n₁ * 1))))))) ∈ reeU0 θ hθ
    have hstep : (n₁ * (n₂ * (n₁ * (n₂ * (n₁ * (n₂ * (n₁ * 1)))))))⁻¹ *
          reeRootSeven K t (θ t) *
          (n₁ * (n₂ * (n₁ * (n₂ * (n₁ * (n₂ * (n₁ * 1))))))) =
        n₁ * (n₂ * (n₁ * (n₂ * (n₁ * (n₂ * (n₁ * reeRootSeven K t (θ t) * n₁) * n₂) *
          n₁) * n₂) * n₁) * n₂) * n₁ := by
      simp only [mul_one, _root_.mul_inv_rev, h1, h2, mul_assoc]
    rw [hstep, e1, e5, e3, e3s, e5b, e1b, e7b]; exact m7

private noncomputable def upperPoints : Subgroup (points K) :=
  Subgroup.comap (points K).subtype (upperTriangularGroup (Fin 26) K)

private lemma mem_upperPoints_iff {g : points K} :
    g ∈ (upperPoints : Subgroup (points K)) ↔
      ((g : GL (Fin 26) K) : Matrix (Fin 26) (Fin 26) K).IsUpperTriangular := by
  exact UpperTriangularGroup.mem_iff

private lemma reeH_sup_reeU0_le_upper (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    reeH θ ⊔ reeU0 θ hθ ≤ upperPoints := by
  refine sup_le ?_ (sup_le (sup_le ?_
    (sup_le (sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_) ?_)) ?_)
  · intro g hg; rcases (mem_reeH_iff θ).mp hg with ⟨u, v, rfl⟩
    exact mem_upperPoints_iff.mpr (isUpperTriangular_reeTorus K u v _ _)
  · intro g hg; rcases (mem_reeR0_iff θ hθ).mp hg with ⟨a, b, rfl⟩
    exact mem_upperPoints_iff.mpr (isUpperTriangular_reeRootZero K a b (θ a) (θ b))
  · intro g hg; rcases (mem_reeR1_iff θ).mp hg with ⟨t, rfl⟩
    exact mem_upperPoints_iff.mpr (isUpperTriangular_reeRootOne K t (θ t))
  · intro g hg; rcases (mem_reeR2_iff θ hθ).mp hg with ⟨a, b, rfl⟩
    exact mem_upperPoints_iff.mpr (isUpperTriangular_reeRootTwo K a b (θ a) (θ b))
  · intro g hg; rcases (mem_reeR3_iff θ).mp hg with ⟨t, rfl⟩
    exact mem_upperPoints_iff.mpr (isUpperTriangular_reeRootThree K t (θ t))
  · intro g hg; rcases (mem_reeR4_iff θ hθ).mp hg with ⟨a, b, rfl⟩
    exact mem_upperPoints_iff.mpr (isUpperTriangular_reeRootFour K a b (θ a) (θ b))
  · intro g hg; rcases (mem_reeR5_iff θ).mp hg with ⟨t, rfl⟩
    exact mem_upperPoints_iff.mpr (isUpperTriangular_reeRootFive K t (θ t))
  · intro g hg; rcases (mem_reeR6_iff θ hθ).mp hg with ⟨a, b, rfl⟩
    exact mem_upperPoints_iff.mpr (isUpperTriangular_reeRootSix K a b (θ a) (θ b))
  · intro g hg; rcases (mem_reeR7_iff θ).mp hg with ⟨t, rfl⟩
    exact mem_upperPoints_iff.mpr (isUpperTriangular_reeRootSeven K t (θ t))

private lemma reeWeyl_pow_mod (k : ℕ) :
    (reeWeylOne K * reeWeylTwo K) ^ k = (reeWeylOne K * reeWeylTwo K) ^ (k % 8) := by
  conv_lhs => rw [← Nat.div_add_mod k 8]
  rw [pow_add, pow_mul, reeWeylOne_mul_two_pow_eight, one_pow, one_mul]

private lemma reeWeyl_one_mul_pow (k : ℕ) :
    reeWeylOne K * (reeWeylOne K * reeWeylTwo K) ^ k =
      (reeWeylOne K * reeWeylTwo K) ^ ((8 - k % 8) % 8) * reeWeylOne K := by
  have hinv : ((reeWeylOne K * reeWeylTwo K) ^ k)⁻¹ =
      (reeWeylOne K * reeWeylTwo K) ^ ((8 - k % 8) % 8) := by
    apply inv_eq_of_mul_eq_one_right
    rw [reeWeyl_pow_mod k, ← pow_add, reeWeyl_pow_mod]
    have hmod : (k % 8 + (8 - k % 8) % 8) % 8 = 0 := by omega
    rw [hmod, pow_zero]
  have hconj : reeWeylOne K * (reeWeylOne K * reeWeylTwo K) ^ k * reeWeylOne K =
      ((reeWeylOne K * reeWeylTwo K) ^ k)⁻¹ := by
    have hstep : MulAut.conj (reeWeylOne K) (reeWeylOne K * reeWeylTwo K) =
        (reeWeylOne K * reeWeylTwo K)⁻¹ := by
      simp only [MulAut.conj_apply, reeWeylOne_inv, _root_.mul_inv_rev, reeWeylTwo_inv]
      rw [← mul_assoc, reeWeylOne_mul_self, one_mul]
    have hpow := map_pow (MulAut.conj (reeWeylOne K)) (reeWeylOne K * reeWeylTwo K) k
    rw [hstep, inv_pow] at hpow
    simpa only [MulAut.conj_apply, reeWeylOne_inv] using hpow
  rw [← hinv, ← hconj, mul_assoc, reeWeylOne_mul_self, mul_one]

private noncomputable def reeWeylSubgroup : Subgroup (points K) where
  carrier := {w | ∃ k < 8,
    w = (reeWeylOne K * reeWeylTwo K) ^ k ∨
      w = (reeWeylOne K * reeWeylTwo K) ^ k * reeWeylOne K}
  one_mem' := ⟨0, by omega, Or.inl (pow_zero _).symm⟩
  mul_mem' := by
    rintro _ _ ⟨k₁, hk₁, rfl | rfl⟩ ⟨k₂, hk₂, rfl | rfl⟩
    · refine ⟨(k₁ + k₂) % 8, Nat.mod_lt _ (by omega), Or.inl ?_⟩
      rw [← pow_add, reeWeyl_pow_mod]
    · refine ⟨(k₁ + k₂) % 8, Nat.mod_lt _ (by omega), Or.inr ?_⟩
      rw [← mul_assoc, ← pow_add, reeWeyl_pow_mod]
    · refine ⟨(k₁ + (8 - k₂ % 8) % 8) % 8, Nat.mod_lt _ (by omega), Or.inr ?_⟩
      rw [mul_assoc, reeWeyl_one_mul_pow, ← mul_assoc, ← pow_add, reeWeyl_pow_mod]
    · refine ⟨(k₁ + (8 - k₂ % 8) % 8) % 8, Nat.mod_lt _ (by omega), Or.inl ?_⟩
      calc (reeWeylOne K * reeWeylTwo K) ^ k₁ * reeWeylOne K *
            ((reeWeylOne K * reeWeylTwo K) ^ k₂ * reeWeylOne K)
          = (reeWeylOne K * reeWeylTwo K) ^ k₁ *
              (reeWeylOne K * (reeWeylOne K * reeWeylTwo K) ^ k₂) * reeWeylOne K := by group
        _ = (reeWeylOne K * reeWeylTwo K) ^ k₁ *
              ((reeWeylOne K * reeWeylTwo K) ^ ((8 - k₂ % 8) % 8) * reeWeylOne K) *
              reeWeylOne K := by rw [reeWeyl_one_mul_pow]
        _ = (reeWeylOne K * reeWeylTwo K) ^ (k₁ + (8 - k₂ % 8) % 8) *
              (reeWeylOne K * reeWeylOne K) := by rw [pow_add]; group
        _ = (reeWeylOne K * reeWeylTwo K) ^ ((k₁ + (8 - k₂ % 8) % 8) % 8) := by
          rw [reeWeylOne_mul_self, mul_one, reeWeyl_pow_mod]
  inv_mem' := by
    rintro _ ⟨k, hk, rfl | rfl⟩
    · refine ⟨(8 - k % 8) % 8, Nat.mod_lt _ (by omega), Or.inl ?_⟩
      apply inv_eq_of_mul_eq_one_right
      rw [← pow_add, reeWeyl_pow_mod]
      have hmod : (k + (8 - k % 8) % 8) % 8 = 0 := by omega
      rw [hmod, pow_zero]
    · refine ⟨k, hk, Or.inr ?_⟩
      apply inv_eq_of_mul_eq_one_right
      calc (reeWeylOne K * reeWeylTwo K) ^ k * reeWeylOne K *
            ((reeWeylOne K * reeWeylTwo K) ^ k * reeWeylOne K)
          = (reeWeylOne K * reeWeylTwo K) ^ k *
              (reeWeylOne K * (reeWeylOne K * reeWeylTwo K) ^ k) * reeWeylOne K := by group
        _ = (reeWeylOne K * reeWeylTwo K) ^ k *
              ((reeWeylOne K * reeWeylTwo K) ^ ((8 - k % 8) % 8) * reeWeylOne K) *
              reeWeylOne K := by rw [reeWeyl_one_mul_pow]
        _ = (reeWeylOne K * reeWeylTwo K) ^ (k + (8 - k % 8) % 8) *
              (reeWeylOne K * reeWeylOne K) := by rw [pow_add]; group
        _ = 1 := by
          rw [reeWeylOne_mul_self, mul_one, reeWeyl_pow_mod]
          have hmod : (k + (8 - k % 8) % 8) % 8 = 0 := by omega
          rw [hmod, pow_zero]

private lemma reeWeyl_mem_subgroup :
    reeWeylOne K ∈ (reeWeylSubgroup : Subgroup (points K)) ∧
      reeWeylTwo K ∈ (reeWeylSubgroup : Subgroup (points K)) := by
  refine ⟨⟨0, by omega, Or.inr (by simp)⟩, ⟨7, by omega, Or.inr ?_⟩⟩
  have h8 : (reeWeylOne K * reeWeylTwo K) ^ 8 = 1 := reeWeylOne_mul_two_pow_eight K
  have h2 : reeWeylTwo K * reeWeylTwo K = 1 := reeWeylTwo_mul_self K
  calc reeWeylTwo K = 1 * reeWeylTwo K := (one_mul _).symm
    _ = (reeWeylOne K * reeWeylTwo K) ^ 8 * reeWeylTwo K := by rw [h8]
    _ = ((reeWeylOne K * reeWeylTwo K) ^ 7 * (reeWeylOne K * reeWeylTwo K)) * reeWeylTwo K := by
      rw [show (8 : ℕ) = 7 + 1 by rfl, pow_succ]
    _ = (reeWeylOne K * reeWeylTwo K) ^ 7 * reeWeylOne K * (reeWeylTwo K * reeWeylTwo K) := by
      group
    _ = (reeWeylOne K * reeWeylTwo K) ^ 7 * reeWeylOne K := by rw [h2, mul_one]

private lemma reeBN_inf (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    (reeH θ ⊔ reeU0 θ hθ) ⊓
        Subgroup.closure ((reeH θ : Set (points K)) ∪ {reeWeylOne K, reeWeylTwo K}) =
      reeH θ := by
  have hN_le : Subgroup.closure ((reeH θ : Set (points K)) ∪ {reeWeylOne K, reeWeylTwo K}) ≤
      reeH θ ⊔ reeWeylSubgroup := by
    rw [Subgroup.closure_le]
    rintro x (hx | rfl | rfl)
    · exact Subgroup.mem_sup_left hx
    · exact Subgroup.mem_sup_right reeWeyl_mem_subgroup.1
    · exact Subgroup.mem_sup_right reeWeyl_mem_subgroup.2
  have hnorm_W : ∀ w ∈ (reeWeylSubgroup : Subgroup (points K)),
      ∀ h ∈ reeH θ, w * h * w⁻¹ ∈ reeH θ := by
    have hn1 : ∀ h ∈ reeH θ, reeWeylOne K * h * (reeWeylOne K)⁻¹ ∈ reeH θ :=
      fun _ hh ↦ reeWeylOne_norm_reeH θ hθ hh
    have hn2 : ∀ h ∈ reeH θ, reeWeylTwo K * h * (reeWeylTwo K)⁻¹ ∈ reeH θ :=
      fun _ hh ↦ reeWeylTwo_norm_reeH θ hh
    have hn12 : ∀ h ∈ reeH θ,
        (reeWeylOne K * reeWeylTwo K) * h * (reeWeylOne K * reeWeylTwo K)⁻¹ ∈ reeH θ := by
      intro h hh
      simpa only [_root_.mul_inv_rev, mul_assoc] using hn1 _ (hn2 h hh)
    have hpow : ∀ k : ℕ, ∀ h ∈ reeH θ,
        (reeWeylOne K * reeWeylTwo K) ^ k * h * ((reeWeylOne K * reeWeylTwo K) ^ k)⁻¹ ∈
          reeH θ := by
      intro k
      induction k with
      | zero => intro h hh; simpa using hh
      | succ k ih =>
        intro h hh
        rw [pow_succ', _root_.mul_inv_rev]
        simpa only [mul_assoc] using hn12 _ (ih h hh)
    rintro _ ⟨k, _, rfl | rfl⟩ h hh
    · exact hpow k h hh
    · simpa only [_root_.mul_inv_rev, mul_assoc] using hpow k _ (hn1 h hh)
  apply le_antisymm
  · rintro x ⟨hxB, hxN⟩
    have hxHW : x ∈ ((reeH θ ⊔ reeWeylSubgroup : Subgroup (points K)) : Set (points K)) :=
      hN_le hxN
    rw [sup_comm, ree_sup_set_mul_eq_comm reeWeylSubgroup (reeH θ) hnorm_W] at hxHW
    rcases hxHW with ⟨h, hh, w, hw, rfl⟩
    have hxU : h * w ∈ (upperPoints : Subgroup (points K)) := reeH_sup_reeU0_le_upper θ hθ hxB
    have hhU : h ∈ (upperPoints : Subgroup (points K)) :=
      reeH_sup_reeU0_le_upper θ hθ (Subgroup.mem_sup_left hh)
    have hwU : w ∈ (upperPoints : Subgroup (points K)) := by
      have := (upperPoints : Subgroup (points K)).mul_mem
        ((upperPoints : Subgroup (points K)).inv_mem hhU) hxU
      simpa [mul_assoc] using this
    rcases hw with ⟨k, hk, rfl | rfl⟩
    · by_cases hk0 : k = 0
      · subst hk0; simpa using hh
      · exact False.elim (not_isUpperTriangular_reeWeyl_pow (A := K) (Nat.pos_of_ne_zero hk0) hk
          (mem_upperPoints_iff.mp hwU))
    · exact False.elim (not_isUpperTriangular_reeWeyl_pow_mul_one (A := K) hk
        (mem_upperPoints_iff.mp hwU))
  · exact le_inf le_sup_left (fun h hh ↦ Subgroup.subset_closure (Or.inl hh))

end ReeSubgroups

section OctagonExistence

private lemma exists_reeTitsOctagon_of_frobeniusSqrt {K : Type} [Field K] [Algebra (ZMod 2) K]
    [Finite K] (θ : K →+* K) (hθ : ∀ z : K, θ (θ z) = z ^ 2) :
    ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L),
      IsGeneralizedPolygon P L 8 ∧ HasPolygonOrder P L (Nat.card K) (Nat.card K ^ 2) := by
  have hcardR0 : Nat.card (reeR0 θ hθ) = Nat.card K ^ 2 := by
    let e : K × K ≃ reeR0 θ hθ := Equiv.ofBijective
      (fun p ↦ ⟨reeRootZero K p.1 p.2 (θ p.1) (θ p.2), ⟨p.1, p.2, rfl⟩⟩)
      ⟨fun p q hpq ↦ by
        have hv : reeRootZero K p.1 p.2 (θ p.1) (θ p.2) =
            reeRootZero K q.1 q.2 (θ q.1) (θ q.2) := congrArg Subtype.val hpq
        have h1 : p.1 = q.1 := by
          have := congrArg
            (fun g : points K ↦ ((g : GL (Fin 26) K) : Matrix (Fin 26) (Fin 26) K) 1 2) hv
          simpa only [reeRootZero_entry_one_two] using this
        have h2 : p.2 = q.2 := by
          have := congrArg
            (fun g : points K ↦ ((g : GL (Fin 26) K) : Matrix (Fin 26) (Fin 26) K) 1 3) hv
          simpa only [reeRootZero_entry_one_three] using this
        exact Prod.ext h1 h2,
      fun ⟨_, a, b, h⟩ ↦ ⟨(a, b), Subtype.ext h.symm⟩⟩
    rw [← Nat.card_congr e, Nat.card_prod, sq]
  have hcardR7 : Nat.card (reeR7 θ) = Nat.card K := by
    let e : K ≃ reeR7 θ := Equiv.ofBijective
      (fun t ↦ ⟨reeRootSeven K t (θ t), ⟨t, rfl⟩⟩)
      ⟨fun t₁ t₂ h ↦ by
        have hv : reeRootSeven K t₁ (θ t₁) = reeRootSeven K t₂ (θ t₂) :=
          congrArg Subtype.val h
        have := congrArg (fun g : points K ↦ ((g : GL (Fin 26) K) : Matrix (Fin 26) (Fin 26) K) 0 1)
          hv
        simpa only [reeRootSeven_entry_zero_one] using this,
      fun ⟨_, t, h⟩ ↦ ⟨t, Subtype.ext h.symm⟩⟩
    exact (Nat.card_congr e).symm
  have hK2 : 2 ≤ Nat.card K := by
    let _ : Fintype K := Fintype.ofFinite K
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hU1_fac : (reeU1' θ hθ : Set (points K)) * (reeR0 θ hθ : Set (points K)) =
      (reeU0 θ hθ : Set (points K)) := by
    rw [reeU0_eq_R0_sup_U1']
    exact (ree_sup_set_mul_eq_comm (reeR0 θ hθ) (reeU1' θ hθ) (reeR0_norm_U1' θ hθ)).symm
  have hU2_fac : (reeU2' θ hθ : Set (points K)) * (reeR7 θ : Set (points K)) =
      (reeU0 θ hθ : Set (points K)) := by
    rw [reeU0_eq_R7_sup_U2']
    exact (ree_sup_set_mul_eq_comm (reeR7 θ) (reeU2' θ hθ) (reeR7_norm_U2' θ hθ)).symm
  refine exists_isGeneralizedPolygon_of_rankTwoSplitOfBorel (by decide : 3 ≤ 8)
    (reeH θ) (reeU0 θ hθ) (reeR0 θ hθ) (reeR7 θ) (reeU1' θ hθ) (reeU2' θ hθ)
    (reeWeylOne K) (reeWeylTwo K)
    (fun _ hh _ hu ↦ reeH_norm_reeU0 θ hθ hh hu)
    (reeBN_inf θ hθ)
    (by rw [reeWeylOne_mul_self]; exact Subgroup.one_mem _)
    (by rw [reeWeylTwo_mul_self]; exact Subgroup.one_mem _)
    (fun _ hh ↦ reeWeylOne_norm_reeH θ hθ hh)
    (fun _ hh ↦ reeWeylTwo_norm_reeH θ hh)
    (by rw [reeWeylOne_mul_two_pow_eight]; exact Subgroup.one_mem _)
    (fun k hk0 hk8 hmem ↦ not_isUpperTriangular_reeWeyl_pow (A := K) hk0 hk8
      (mem_upperPoints_iff.mp (reeH_sup_reeU0_le_upper θ hθ (Subgroup.mem_sup_left hmem))))
    (reeR0_le_U0 θ hθ) (reeU1'_le_U0 θ hθ) hU1_fac (reeU1'_conj_n1 θ hθ)
    (fun u hu ↦ by simpa [reeWeylOne_mul_self] using hu)
    ?_
    (fun k hk u hu ↦ reeR0_pos_conj θ hθ hk hu)
    (by rw [hcardR0]; exact hK2.trans (Nat.le_self_pow (by decide) _))
    (reeR7_le_U0 θ hθ) (reeU2'_le_U0 θ hθ) hU2_fac (reeU2'_conj_n2 θ hθ)
    (fun u hu ↦ by simpa [reeWeylTwo_mul_self] using hu)
    ?_
    (fun k hk u hu ↦ reeR7_pos_conj θ hθ hk hu)
    (by rw [hcardR7]; exact hK2) |>.imp fun P ⟨L, _, _, _, hGP, hOrd⟩ ↦ ?_
  · intro u hu hne
    rcases (mem_reeR0_iff θ hθ).mp hu with ⟨a, b, rfl⟩
    have hab : a ≠ 0 ∨ b ≠ 0 := by
      by_contra h
      push Not at h
      rcases h with ⟨rfl, rfl⟩
      exact hne (by simp [map_zero])
    have hf : a ^ 2 * θ a + a * b + θ b ≠ 0 := reeSuzukiNorm_ne_zero θ hθ hab
    have htf_eq : θ (a ^ 2 * θ a + a * b + θ b) = a ^ 2 * θ a ^ 2 + θ a * θ b + b ^ 2 := by
      simp only [map_add, map_mul, map_pow, hθ]
      ring
    have htf : a ^ 2 * θ a ^ 2 + θ a * θ b + b ^ 2 ≠ 0 := by
      rw [← htf_eq]; exact theta_ne_zero θ hθ hf
    let f := a ^ 2 * θ a + a * b + θ b
    let tf := a ^ 2 * θ a ^ 2 + θ a * θ b + b ^ 2
    have hbr := reeWeylOne_bruhat hf htf
    have hθf : θ f = tf := htf_eq
    have hθa1 : θ ((a * θ a + b) / f) = (a ^ 2 * θ a + θ b) / tf := by
      rw [map_div₀, map_add, map_mul, hθ, hθf]; ring
    have hθb1 : θ (b / tf) = θ b / f ^ 2 := by
      rw [map_div₀, ← hθf, hθ]
    have hθa2 : θ (b / f) = θ b / tf := by rw [map_div₀, hθf]
    have hθb2 : θ (a / f) = θ a / tf := by rw [map_div₀, hθf]
    have hT_mem : reeTorus K 1 (Units.mk0 f hf)⁻¹ 1 (Units.mk0 tf htf)⁻¹ ∈ reeH θ := by
      rw [mem_reeH_iff]
      refine ⟨1, (Units.mk0 f hf)⁻¹, ?_⟩
      have huf : Units.map θ.toMonoidHom (Units.mk0 f hf)⁻¹ = (Units.mk0 tf htf)⁻¹ := by
        ext
        simp only [Units.val_inv_eq_inv_val, units_map_theta_val, Units.val_mk0, map_inv₀, hθf]
      rw [map_one, huf]
    refine ⟨reeRootZero K ((a * θ a + b) / f) (b / tf) ((a ^ 2 * θ a + θ b) / tf) (θ b / f ^ 2) *
        reeTorus K 1 (Units.mk0 f hf)⁻¹ 1 (Units.mk0 tf htf)⁻¹,
      Subgroup.mul_mem _
        (Subgroup.mem_sup_right (reeR0_le_U0 θ hθ ((mem_reeR0_iff θ hθ).mpr
          ⟨(a * θ a + b) / f, b / tf, by rw [hθa1, hθb1]⟩)))
        (Subgroup.mem_sup_left hT_mem),
      reeRootZero K (b / f) (a / f) (θ b / tf) (θ a / tf),
      (mem_reeR0_iff θ hθ).mpr ⟨b / f, a / f, by rw [hθa2, hθb2]⟩, ?_⟩
    rw [reeWeylOne_inv]
    simpa only [f, tf] using hbr
  · intro u hu hne
    rcases (mem_reeR7_iff θ).mp hu with ⟨t, rfl⟩
    have ht : t ≠ 0 := by
      intro h0; subst h0; exact hne (by simp [map_zero])
    have htt : θ t ≠ 0 := theta_ne_zero θ hθ ht
    have hbr := reeWeylTwo_bruhat ht htt
    have hT_mem : reeTorus K (Units.mk0 t ht)⁻¹ 1 (Units.mk0 (θ t) htt)⁻¹ 1 ∈ reeH θ := by
      rw [mem_reeH_iff]
      refine ⟨(Units.mk0 t ht)⁻¹, 1, ?_⟩
      have hut : Units.map θ.toMonoidHom (Units.mk0 t ht)⁻¹ = (Units.mk0 (θ t) htt)⁻¹ := by
        ext
        simp only [Units.val_inv_eq_inv_val, units_map_theta_val, Units.val_mk0, map_inv₀]
      rw [map_one, hut]
    refine ⟨reeRootSeven K t⁻¹ (θ t)⁻¹ *
        reeTorus K (Units.mk0 t ht)⁻¹ 1 (Units.mk0 (θ t) htt)⁻¹ 1,
      Subgroup.mul_mem _
        (Subgroup.mem_sup_right (reeR7_le_U0 θ hθ ((mem_reeR7_iff θ).mpr
          ⟨t⁻¹, by rw [map_inv₀]⟩)))
        (Subgroup.mem_sup_left hT_mem),
      reeRootSeven K t⁻¹ (θ t)⁻¹,
      (mem_reeR7_iff θ).mpr ⟨t⁻¹, by rw [map_inv₀]⟩, ?_⟩
    rw [reeWeylTwo_inv]
    exact hbr
  · rw [hcardR0, hcardR7] at hOrd
    exact ⟨L, inferInstance, inferInstance, inferInstance, hGP, hOrd⟩

/-- Existence of the Ree–Tits generalized `8`-gon `O(2 ^ (2 * e + 1))` of polygon order
`(2 ^ (2 * e + 1), 2 ^ (4 * e + 2))` for every `e : ℕ`. -/
theorem exists_reeTitsOctagon (e : ℕ) :
    ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L),
      IsGeneralizedPolygon P L 8 ∧
        HasPolygonOrder P L (2 ^ (2 * e + 1)) (2 ^ (4 * e + 2)) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := GaloisField 2 (2 * e + 1)
  have hcard : Nat.card K = 2 ^ (2 * e + 1) := GaloisField.card 2 (2 * e + 1) (by omega)
  have hθ : ∀ z : K, iterateFrobenius K 2 (e + 1) (iterateFrobenius K 2 (e + 1) z) = z ^ 2 := by
    intro z
    let _ : Fintype K := Fintype.ofFinite K
    rw [← iterateFrobenius_add_apply, iterateFrobenius_def]
    have hpow : 2 ^ (e + 1 + (e + 1)) = 2 ^ (2 * e + 1) * 2 := by
      rw [← pow_succ]; congr 1; omega
    have hft : Fintype.card K = 2 ^ (2 * e + 1) := by
      rw [← Nat.card_eq_fintype_card, hcard]
    rw [hpow, pow_mul, ← hft, FiniteField.pow_card]
  obtain ⟨P, L, instFP, instFL, instMem, hGP, hOrd⟩ :=
    exists_reeTitsOctagon_of_frobeniusSqrt (K := K) (iterateFrobenius K 2 (e + 1)) hθ
  have hsq : (2 ^ (2 * e + 1)) ^ 2 = 2 ^ (4 * e + 2) := by
    rw [← pow_mul]; congr 1; omega
  rw [hcard, hsq] at hOrd
  exact ⟨P, L, instFP, instFL, instMem, hGP, hOrd⟩

end OctagonExistence

end Configuration
end
