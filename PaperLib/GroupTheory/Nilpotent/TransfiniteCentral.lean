module

public import PaperLib.GroupTheory.LimitGroup.Magnus
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.SetTheory.Ordinal.Arithmetic

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import TauCeti.GroupTheory.FreeGroup.LowerCentralSeries

/-!
# Transfinite Lower Central Series and Transfinitely Nilpotent Groups

This module develops the `Ordinal`-indexed transfinite lower central series
`Subgroup.transfiniteLowerCentral` of a subgroup (and of a group via `⊤`), defines transfinite
nilpotence (`Group.IsTransfinitelyNilpotent`), proves that every free group `FreeGroup X` is
transfinitely nilpotent at ordinal `ω` via the Magnus homomorphism (`FreeGroup.magnusHom`), and
exhibits non-nilpotent transfinitely nilpotent and non-transfinitely-nilpotent witnesses.

## Main declarations

* `Subgroup.transfiniteLowerCentral`, `Subgroup.transfiniteLowerCentral_zero`,
  `Subgroup.transfiniteLowerCentral_add_one`, `Subgroup.transfiniteLowerCentral_succ`,
  `Subgroup.transfiniteLowerCentral_limit`, `Subgroup.transfiniteLowerCentral_natCast`,
  `Subgroup.transfiniteLowerCentral_omega0`, `Subgroup.transfiniteLowerCentral_antitone`,
  `Subgroup.transfiniteLowerCentral_normal`, `Subgroup.transfiniteLowerCentral_characteristic`,
  `Subgroup.map_transfiniteLowerCentral_le`, `Subgroup.comap_transfiniteLowerCentral_mulEquiv`.
* `Group.IsTransfinitelyNilpotent`, `Group.isTransfinitelyNilpotent_iff`,
  `Group.isTransfinitelyNilpotent_congr`, `Group.isTransfinitelyNilpotent_of_isNilpotent`,
  `Subgroup.isTransfinitelyNilpotent_of_le`,
  `Group.IsTransfinitelyNilpotent.commutator_ne_top_of_nontrivial`.
* `FreeGroup.transfiniteLowerCentral_omega0`, `FreeGroup.instIsTransfinitelyNilpotent`.
* `FreeGroup.isTransfinitelyNilpotent_finTwo_and_not_isNilpotent`,
  `AlternatingGroup.not_isTransfinitelyNilpotent_finFive`.
-/

@[expose] public section

open scoped commutatorElement

namespace Subgroup

section TransfiniteLowerCentral

universe u

variable {G : Type u} [Group G] (H : Subgroup G)

/-- The **transfinite lower central series** of a subgroup `H : Subgroup G`, indexed by
ordinals:
* `γ₀(H) = H`,
* `γ_{α + 1}(H) = ⁅γ_α(H), H⁆`,
* `γ_λ(H) = ⨅ β < λ, γ_β(H)` for limit ordinals `λ`.

On finite ordinals `(n : ℕ)`, this agrees with Mathlib's `H.lowerCentralSeries n`. -/
noncomputable def transfiniteLowerCentral (H : Subgroup G) (α : Ordinal.{u}) : Subgroup G :=
  Ordinal.limitRecOn α H (fun _ S ↦ ⁅S, H⁆)
    (fun α _ f ↦ ⨅ β : {β : Ordinal.{u} // β < α}, f β.1 β.2)

@[simp]
theorem transfiniteLowerCentral_zero : H.transfiniteLowerCentral 0 = H :=
  Ordinal.limitRecOn_zero _ _ _

@[simp]
theorem transfiniteLowerCentral_add_one (α : Ordinal.{u}) :
    H.transfiniteLowerCentral (α + 1) = ⁅H.transfiniteLowerCentral α, H⁆ :=
  Ordinal.limitRecOn_add_one _ _ _ _

theorem transfiniteLowerCentral_succ (α : Ordinal.{u}) :
    H.transfiniteLowerCentral (Order.succ α) = ⁅H.transfiniteLowerCentral α, H⁆ := by
  rw [Order.succ_eq_add_one, transfiniteLowerCentral_add_one]

theorem transfiniteLowerCentral_limit {α : Ordinal.{u}} (hα : Order.IsSuccLimit α) :
    H.transfiniteLowerCentral α =
      ⨅ β : {β : Ordinal.{u} // β < α}, H.transfiniteLowerCentral β.1 := by
  unfold transfiniteLowerCentral
  exact Ordinal.limitRecOn_limit _ _ _ _ hα

/-- On finite ordinals `n : ℕ`, `H.transfiniteLowerCentral n` coincides with
`H.lowerCentralSeries n`. -/
@[simp]
theorem transfiniteLowerCentral_natCast (n : ℕ) :
    H.transfiniteLowerCentral (n : Ordinal.{u}) = H.lowerCentralSeries n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, transfiniteLowerCentral_add_one, lowerCentralSeries_succ, ih]

/-- At the first infinite ordinal `ω₀`,
`H.transfiniteLowerCentral ω₀ = ⨅ n : ℕ, H.lowerCentralSeries n`. -/
theorem transfiniteLowerCentral_omega0 :
    H.transfiniteLowerCentral Ordinal.omega0 = ⨅ n : ℕ, H.lowerCentralSeries n := by
  rw [H.transfiniteLowerCentral_limit Ordinal.isSuccLimit_omega0]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun n ↦ ?_
    refine iInf_le_of_le ⟨(n : Ordinal.{u}), Ordinal.natCast_lt_omega0 n⟩ ?_
    rw [transfiniteLowerCentral_natCast]
  · refine le_iInf fun ⟨β, hβ⟩ ↦ ?_
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hβ
    rw [transfiniteLowerCentral_natCast]
    exact iInf_le _ n

private theorem iInf_normal {ι : Sort*} {S : ι → Subgroup G} (hS : ∀ i, (S i).Normal) :
    (⨅ i, S i).Normal where
  conj_mem n hn g := by
    rw [Subgroup.mem_iInf] at hn ⊢
    exact fun i ↦ (hS i).conj_mem n (hn i) g

/-- Normality is preserved along the transfinite lower central series. -/
instance transfiniteLowerCentral_normal [H.Normal] (α : Ordinal.{u}) :
    (H.transfiniteLowerCentral α).Normal := by
  refine Ordinal.limitRecOn α (motive := fun α ↦ (H.transfiniteLowerCentral α).Normal) ?_ ?_ ?_
  · rw [transfiniteLowerCentral_zero]; infer_instance
  · intro α _; rw [transfiniteLowerCentral_add_one]; infer_instance
  · intro α hα ih
    rw [transfiniteLowerCentral_limit H hα]
    exact iInf_normal fun ⟨β, hβ⟩ ↦ ih β hβ

/-- Characteristicity is preserved along the transfinite lower central series. -/
instance transfiniteLowerCentral_characteristic [H.Characteristic] (α : Ordinal.{u}) :
    (H.transfiniteLowerCentral α).Characteristic := by
  refine Ordinal.limitRecOn α (motive := fun α ↦ (H.transfiniteLowerCentral α).Characteristic)
    ?_ ?_ ?_
  · rw [transfiniteLowerCentral_zero]; infer_instance
  · intro α _; rw [transfiniteLowerCentral_add_one]; infer_instance
  · intro α hα ih
    rw [transfiniteLowerCentral_limit H hα]
    have : ∀ β : {β : Ordinal.{u} // β < α}, (H.transfiniteLowerCentral β.1).Characteristic :=
      fun ⟨β, hβ⟩ ↦ ih β hβ
    infer_instance

/-- Every element of `H` normalizes every term of `H.transfiniteLowerCentral`. -/
theorem le_normalizer_transfiniteLowerCentral (α : Ordinal.{u}) :
    H ≤ Subgroup.normalizer (H.transfiniteLowerCentral α : Set G) := by
  refine Ordinal.limitRecOn α
    (motive := fun α ↦ H ≤ Subgroup.normalizer (H.transfiniteLowerCentral α : Set G)) ?_ ?_ ?_
  · rw [transfiniteLowerCentral_zero]; exact Subgroup.le_normalizer
  · intro α _
    rw [transfiniteLowerCentral_add_one]
    exact normalizer_commutator_ge_right (H₁ := H.transfiniteLowerCentral α) (H₂ := H)
  · intro α hα ih
    rw [transfiniteLowerCentral_limit H hα]
    intro h hh
    rw [Subgroup.mem_normalizer_iff]
    intro x
    simp only [Subgroup.mem_iInf]
    refine forall_congr' fun ⟨β, hβ⟩ ↦ ?_
    have hnorm := ih β hβ hh
    rw [Subgroup.mem_normalizer_iff] at hnorm
    exact hnorm x

/-- The transfinite lower central series is antitone in the ordinal index. -/
theorem transfiniteLowerCentral_antitone : Antitone H.transfiniteLowerCentral := by
  intro α β hαβ
  induction β using WellFoundedLT.induction generalizing α with
  | ind β ih =>
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · exact le_rfl
    · refine Ordinal.limitRecOn β
        (motive := fun β ↦
          (∀ γ < β, ∀ δ ≤ γ, H.transfiniteLowerCentral γ ≤ H.transfiniteLowerCentral δ) →
          α < β → H.transfiniteLowerCentral β ≤ H.transfiniteLowerCentral α) ?_ ?_ ?_ ih hlt
      · intro _ h0; exact (not_lt_bot h0).elim
      · intro γ _ ih' hαγ
        rw [transfiniteLowerCentral_add_one]
        have hle : α ≤ γ := Order.lt_add_one_iff.mp hαγ
        have hstep : ⁅H.transfiniteLowerCentral γ, H⁆ ≤ H.transfiniteLowerCentral γ := by
          rw [← le_normalizer_iff_commutator_le_left]
          exact H.le_normalizer_transfiniteLowerCentral γ
        exact hstep.trans (ih' γ (Order.lt_succ γ) α hle)
      · intro o ho _ _ hαo
        rw [transfiniteLowerCentral_limit H ho]
        exact iInf_le (fun β : {β : Ordinal.{u} // β < o} ↦ H.transfiniteLowerCentral β.1)
          ⟨α, hαo⟩

/-- Monotonicity of `transfiniteLowerCentral` in the subgroup argument `H`. -/
theorem transfiniteLowerCentral_mono {H₁ H₂ : Subgroup G} (h : H₁ ≤ H₂) (α : Ordinal.{u}) :
    H₁.transfiniteLowerCentral α ≤ H₂.transfiniteLowerCentral α := by
  refine Ordinal.limitRecOn α
    (motive := fun α ↦ H₁.transfiniteLowerCentral α ≤ H₂.transfiniteLowerCentral α) ?_ ?_ ?_
  · rw [transfiniteLowerCentral_zero, transfiniteLowerCentral_zero]; exact h
  · intro α ih
    rw [transfiniteLowerCentral_add_one, transfiniteLowerCentral_add_one]
    exact commutator_mono ih h
  · intro o ho ih
    rw [transfiniteLowerCentral_limit H₁ ho, transfiniteLowerCentral_limit H₂ ho]
    exact iInf_mono fun ⟨β, hβ⟩ ↦ ih β hβ

/-- Group homomorphisms carry `H.transfiniteLowerCentral α` into
`(H.map φ).transfiniteLowerCentral α` for matching-universe groups. -/
theorem map_transfiniteLowerCentral_le {K : Type u} [Group K] (φ : G →* K) (α : Ordinal.{u}) :
    (H.transfiniteLowerCentral α).map φ ≤ (H.map φ).transfiniteLowerCentral α := by
  refine Ordinal.limitRecOn α
    (motive := fun α ↦ (H.transfiniteLowerCentral α).map φ ≤ (H.map φ).transfiniteLowerCentral α)
    ?_ ?_ ?_
  · rw [transfiniteLowerCentral_zero, transfiniteLowerCentral_zero]
  · intro α ih
    rw [transfiniteLowerCentral_add_one, transfiniteLowerCentral_add_one, Subgroup.map_commutator]
    exact commutator_mono_left ih
  · intro o ho ih
    rw [transfiniteLowerCentral_limit H ho, transfiniteLowerCentral_limit (H.map φ) ho]
    refine le_iInf fun ⟨β, hβ⟩ ↦ ?_
    exact (Subgroup.map_mono (iInf_le (fun x : {x : Ordinal.{u} // x < o} ↦
      H.transfiniteLowerCentral x.1) ⟨β, hβ⟩)).trans (ih β hβ)

/-- Group isomorphisms preserve the transfinite lower central series. -/
theorem map_transfiniteLowerCentral_mulEquiv {K : Type u} [Group K] (e : G ≃* K)
    (α : Ordinal.{u}) :
    (H.transfiniteLowerCentral α).map e.toMonoidHom =
      (H.map e.toMonoidHom).transfiniteLowerCentral α := by
  refine le_antisymm (H.map_transfiniteLowerCentral_le e.toMonoidHom α) ?_
  have hback := (H.map e.toMonoidHom).map_transfiniteLowerCentral_le e.symm.toMonoidHom α
  rw [Subgroup.map_map] at hback
  have hid : (e.symm.toMonoidHom.comp e.toMonoidHom) = MonoidHom.id G := by
    ext x; simp
  rw [hid, Subgroup.map_id] at hback
  intro y hy
  refine ⟨e.symm y, hback ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩

/-- Preimage under a group isomorphism preserves the transfinite lower central series. -/
theorem comap_transfiniteLowerCentral_mulEquiv {K : Type u} [Group K] (e : G ≃* K)
    (L : Subgroup K) (α : Ordinal.{u}) :
    (L.transfiniteLowerCentral α).comap e.toMonoidHom =
      (L.comap e.toMonoidHom).transfiniteLowerCentral α := by
  have heq : L = (L.comap e.toMonoidHom).map e.toMonoidHom := by
    ext x
    refine ⟨fun hx ↦ ⟨e.symm x, ?_, e.apply_symm_apply x⟩, ?_⟩
    · change e (e.symm x) ∈ L
      rwa [e.apply_symm_apply]
    · rintro ⟨y, hy, rfl⟩
      exact hy
  conv_lhs => rw [heq, ← map_transfiniteLowerCentral_mulEquiv (L.comap e.toMonoidHom) e α]
  ext x
  simp

/-- Once the transfinite lower central series stabilizes at a successor step `α + 1`, it stays
constant for all ordinals `β ≥ α`. -/
theorem transfiniteLowerCentral_eq_of_le_of_add_one_eq {α β : Ordinal.{u}}
    (hstab : H.transfiniteLowerCentral (α + 1) = H.transfiniteLowerCentral α)
    (hαβ : α ≤ β) : H.transfiniteLowerCentral β = H.transfiniteLowerCentral α := by
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · rfl
    · refine Ordinal.limitRecOn β
        (motive := fun β ↦ (∀ γ < β, α ≤ γ → H.transfiniteLowerCentral γ =
          H.transfiniteLowerCentral α) → α < β →
          H.transfiniteLowerCentral β = H.transfiniteLowerCentral α) ?_ ?_ ?_ ih hlt
      · intro _ h0; exact (not_lt_bot h0).elim
      · intro γ _ ih' hαγ
        have hle : α ≤ γ := Order.lt_add_one_iff.mp hαγ
        rw [transfiniteLowerCentral_add_one, ih' γ (Order.lt_succ γ) hle,
          ← transfiniteLowerCentral_add_one, hstab]
      · intro o ho _ ih' hαo
        rw [transfiniteLowerCentral_limit H ho]
        refine le_antisymm ?_ ?_
        · exact iInf_le (fun x : {x : Ordinal.{u} // x < o} ↦ H.transfiniteLowerCentral x.1)
            ⟨α, hαo⟩
        · refine le_iInf fun ⟨γ, hγ⟩ ↦ ?_
          rcases le_or_gt α γ with hαγ | hγα
          · rw [ih' γ hγ hαγ]
          · exact H.transfiniteLowerCentral_antitone hγα.le

end TransfiniteLowerCentral

end Subgroup

namespace Group

universe u

/-- A group `G` is **transfinitely nilpotent** when its `Ordinal`-indexed transfinite lower
central series reaches `⊥`. -/
class IsTransfinitelyNilpotent (G : Type u) [Group G] : Prop where
  transfinitely_nilpotent :
    ∃ α : Ordinal.{u}, (⊤ : Subgroup G).transfiniteLowerCentral α = ⊥

/-- Equational characterization of `Group.IsTransfinitelyNilpotent`. -/
theorem isTransfinitelyNilpotent_iff (G : Type u) [Group G] :
    IsTransfinitelyNilpotent G ↔
      ∃ α : Ordinal.{u}, (⊤ : Subgroup G).transfiniteLowerCentral α = ⊥ :=
  ⟨fun h ↦ h.transfinitely_nilpotent, fun h ↦ ⟨h⟩⟩

/-- Transfinite nilpotence transfers across group isomorphisms. -/
theorem isTransfinitelyNilpotent_congr {G H : Type u} [Group G] [Group H] (e : G ≃* H) :
    IsTransfinitelyNilpotent G ↔ IsTransfinitelyNilpotent H := by
  simp only [isTransfinitelyNilpotent_iff]
  refine exists_congr fun α ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hmap := (⊤ : Subgroup G).map_transfiniteLowerCentral_mulEquiv e α
    have htop : Subgroup.map e.toMonoidHom ⊤ = (⊤ : Subgroup H) :=
      Subgroup.map_top_of_surjective _ e.surjective
    rw [htop, h, Subgroup.map_bot] at hmap
    exact hmap.symm
  · have hcomap := Subgroup.comap_transfiniteLowerCentral_mulEquiv e (⊤ : Subgroup H) α
    rw [Subgroup.comap_top, h] at hcomap
    have hbot : (⊥ : Subgroup H).comap e.toMonoidHom = ⊥ := by
      ext x
      simp
    rw [hbot] at hcomap
    exact hcomap.symm

/-- Every nilpotent group is transfinitely nilpotent (at a finite ordinal). -/
instance isTransfinitelyNilpotent_of_isNilpotent (G : Type u) [Group G] [hG : IsNilpotent G] :
    IsTransfinitelyNilpotent G := by
  obtain ⟨n, hn⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp hG
  refine ⟨(n : Ordinal.{u}), ?_⟩
  rw [Subgroup.transfiniteLowerCentral_natCast]
  exact hn

/-- Every subgroup of a transfinitely nilpotent group is transfinitely nilpotent. -/
theorem _root_.Subgroup.isTransfinitelyNilpotent_of_isTransfinitelyNilpotent
    {G : Type u} [Group G] [hG : IsTransfinitelyNilpotent G] (K : Subgroup G) :
    IsTransfinitelyNilpotent K := by
  obtain ⟨α, hα⟩ := hG.transfinitely_nilpotent
  refine ⟨α, ?_⟩
  have hmap := (⊤ : Subgroup K).map_transfiniteLowerCentral_le K.subtype α
  have hle : (⊤ : Subgroup K).map K.subtype ≤ (⊤ : Subgroup G) := le_top
  have hmono := Subgroup.transfiniteLowerCentral_mono hle α
  rw [hα] at hmono
  have htop : ((⊤ : Subgroup K).transfiniteLowerCentral α).map K.subtype = ⊥ :=
    le_bot_iff.mp (hmap.trans hmono)
  rw [Subgroup.eq_bot_iff_forall]
  intro x hx
  have hx' : K.subtype x ∈ Subgroup.map K.subtype ((⊤ : Subgroup K).transfiniteLowerCentral α) :=
    ⟨x, hx, rfl⟩
  rw [htop, Subgroup.mem_bot] at hx'
  exact K.subtype_injective hx'

/-- A nontrivial transfinitely nilpotent group cannot be perfect (`[G, G] ≠ ⊤`). -/
theorem IsTransfinitelyNilpotent.commutator_ne_top_of_nontrivial {G : Type u} [Group G]
    [hG : IsTransfinitelyNilpotent G] [Nontrivial G] :
    _root_.commutator G ≠ ⊤ := by
  intro hperf
  obtain ⟨α, hα⟩ := hG.transfinitely_nilpotent
  have h1 : (⊤ : Subgroup G).transfiniteLowerCentral (0 + 1) =
      (⊤ : Subgroup G).transfiniteLowerCentral 0 := by
    rw [Subgroup.transfiniteLowerCentral_add_one, Subgroup.transfiniteLowerCentral_zero]
    exact hperf
  have hstab := Subgroup.transfiniteLowerCentral_eq_of_le_of_add_one_eq (⊤ : Subgroup G) h1
    (bot_le : (0 : Ordinal.{u}) ≤ α)
  rw [hα, Subgroup.transfiniteLowerCentral_zero] at hstab
  exact bot_ne_top hstab

end Group

/-! ### Transfinite Nilpotence of Free Groups via Magnus Series -/

namespace FreeGroup

section MagnusIntersection

open TauCeti.WordSeries

private def VanishesBelow {X : Type*} (n : ℕ) (F : TauCeti.WordSeries X ℤ) : Prop :=
  ∀ w : FreeMonoid X, w.toList.length ≤ n → coeff w F = 0

private lemma vanishesBelow_zero_sub_one {X : Type*} {f : TauCeti.WordSeries X ℤ}
    (hc : constantCoeff f = 1) :
    VanishesBelow 0 (f - 1) := by
  classical
  intro w hw
  have hw1 : w = 1 := FreeMonoid.ext (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hw))
  rw [hw1, sub_eq_add_neg, coeff_add, coeff_neg, coeff_one, ite_eq_left rfl,
    ← constantCoeff_apply, hc]
  omega

private lemma vanishesBelow_add {X : Type*} {n : ℕ} {F G : TauCeti.WordSeries X ℤ}
    (hF : VanishesBelow n F) (hG : VanishesBelow n G) : VanishesBelow n (F + G) := by
  intro w hw
  rw [coeff_add, hF w hw, hG w hw, add_zero]

private lemma vanishesBelow_neg {X : Type*} {n : ℕ} {F : TauCeti.WordSeries X ℤ}
    (hF : VanishesBelow n F) : VanishesBelow n (-F) := by
  intro w hw
  rw [coeff_neg, hF w hw, neg_zero]

private lemma coeff_mul_eq_zero_of_length_add {X : Type*} {F G : TauCeti.WordSeries X ℤ}
    {w : FreeMonoid X}
    (h : ∀ u v : FreeMonoid X, u.toList.length + v.toList.length = w.toList.length →
      F.coeff u * G.coeff v = 0) :
    (F * G).coeff w = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hlen := congrArg List.length
    (congrArg FreeMonoid.toList (Finset.mem_mulAntidiagonal.mp hp))
  rw [FreeMonoid.toList_mul, List.length_append] at hlen
  exact h p.1 p.2 hlen

private lemma vanishesBelow_mul_left {X : Type*} {n : ℕ} {F : TauCeti.WordSeries X ℤ}
    (hF : VanishesBelow n F) (G : TauCeti.WordSeries X ℤ) : VanishesBelow n (F * G) :=
  fun _ hw ↦ coeff_mul_eq_zero_of_length_add fun u _ hlen ↦ by
    rw [hF u (by omega), zero_mul]

private lemma vanishesBelow_mul_succ_left {X : Type*} {n : ℕ} {F G : TauCeti.WordSeries X ℤ}
    (hF : VanishesBelow n F) (hG : VanishesBelow 0 G) : VanishesBelow (n + 1) (F * G) :=
  fun _ hw ↦ coeff_mul_eq_zero_of_length_add fun u v hlen ↦ by
    rcases Nat.eq_zero_or_pos v.toList.length with h2 | h2
    · rw [hG v h2.le, mul_zero]
    · rw [hF u (by omega), zero_mul]

private lemma vanishesBelow_mul_succ_right {X : Type*} {n : ℕ} {F G : TauCeti.WordSeries X ℤ}
    (hF : VanishesBelow 0 F) (hG : VanishesBelow n G) : VanishesBelow (n + 1) (F * G) :=
  fun _ hw ↦ coeff_mul_eq_zero_of_length_add fun u v hlen ↦ by
    rcases Nat.eq_zero_or_pos u.toList.length with h1 | h1
    · rw [hF u h1.le, zero_mul]
    · rw [hG v (by omega), mul_zero]

private lemma vanishesBelow_inv_sub_one {X : Type*} {n : ℕ} {a : (TauCeti.WordSeries X ℤ)ˣ}
    (ha : VanishesBelow n ((a : TauCeti.WordSeries X ℤ) - 1)) :
    VanishesBelow n (((a⁻¹ : (TauCeti.WordSeries X ℤ)ˣ) : TauCeti.WordSeries X ℤ) - 1) := by
  have heq : ((a⁻¹ : (TauCeti.WordSeries X ℤ)ˣ) : TauCeti.WordSeries X ℤ) - 1 =
      -(((a : TauCeti.WordSeries X ℤ) - 1) *
        ((a⁻¹ : (TauCeti.WordSeries X ℤ)ˣ) : TauCeti.WordSeries X ℤ)) := by
    have hmul : (a : TauCeti.WordSeries X ℤ) *
        ((a⁻¹ : (TauCeti.WordSeries X ℤ)ˣ) : TauCeti.WordSeries X ℤ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [sub_mul, one_mul, hmul, neg_sub]
  rw [heq]
  exact vanishesBelow_neg (vanishesBelow_mul_left ha _)

private lemma vanishesBelow_mul_sub_one {X : Type*} {n : ℕ} {a b : (TauCeti.WordSeries X ℤ)ˣ}
    (ha : VanishesBelow n ((a : TauCeti.WordSeries X ℤ) - 1))
    (hb : VanishesBelow n ((b : TauCeti.WordSeries X ℤ) - 1)) :
    VanishesBelow n (((a * b : (TauCeti.WordSeries X ℤ)ˣ) : TauCeti.WordSeries X ℤ) - 1) := by
  have heq : ((a * b : (TauCeti.WordSeries X ℤ)ˣ) : TauCeti.WordSeries X ℤ) - 1 =
      ((a : TauCeti.WordSeries X ℤ) - 1) * (b : TauCeti.WordSeries X ℤ) +
        ((b : TauCeti.WordSeries X ℤ) - 1) := by
    rw [Units.val_mul, sub_mul, one_mul]
    abel
  rw [heq]
  exact vanishesBelow_add (vanishesBelow_mul_left ha _) hb

private lemma vanishesBelow_commutator_sub_one {X : Type*} {n : ℕ}
    {a b : (TauCeti.WordSeries X ℤ)ˣ}
    (ha : VanishesBelow n ((a : TauCeti.WordSeries X ℤ) - 1))
    (hb : VanishesBelow 0 ((b : TauCeti.WordSeries X ℤ) - 1)) :
    VanishesBelow (n + 1)
      (((⁅a, b⁆ : (TauCeti.WordSeries X ℤ)ˣ) : TauCeti.WordSeries X ℤ) - 1) := by
  have heq : ((⁅a, b⁆ : (TauCeti.WordSeries X ℤ)ˣ) : TauCeti.WordSeries X ℤ) - 1 =
      (((a : TauCeti.WordSeries X ℤ) - 1) * ((b : TauCeti.WordSeries X ℤ) - 1) +
        -(((b : TauCeti.WordSeries X ℤ) - 1) * ((a : TauCeti.WordSeries X ℤ) - 1))) *
          ((a⁻¹ : (TauCeti.WordSeries X ℤ)ˣ) : TauCeti.WordSeries X ℤ) *
            ((b⁻¹ : (TauCeti.WordSeries X ℤ)ˣ) : TauCeti.WordSeries X ℤ) := by
    have hmul_a : (a : TauCeti.WordSeries X ℤ) *
        ((a⁻¹ : (TauCeti.WordSeries X ℤ)ˣ) : TauCeti.WordSeries X ℤ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hmul_b : (b : TauCeti.WordSeries X ℤ) *
        ((b⁻¹ : (TauCeti.WordSeries X ℤ)ˣ) : TauCeti.WordSeries X ℤ) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have h1 : (((a : TauCeti.WordSeries X ℤ) - 1) * ((b : TauCeti.WordSeries X ℤ) - 1) +
        -(((b : TauCeti.WordSeries X ℤ) - 1) * ((a : TauCeti.WordSeries X ℤ) - 1))) =
        (a : TauCeti.WordSeries X ℤ) * (b : TauCeti.WordSeries X ℤ) -
          (b : TauCeti.WordSeries X ℤ) * (a : TauCeti.WordSeries X ℤ) := by
      simp only [mul_sub, sub_mul, mul_one, one_mul]
      abel
    rw [h1, sub_mul, sub_mul, mul_assoc (b : TauCeti.WordSeries X ℤ) (a : TauCeti.WordSeries X ℤ),
      hmul_a, mul_one, hmul_b, commutatorElement_def, Units.val_mul, Units.val_mul, Units.val_mul]
  rw [heq]
  exact vanishesBelow_mul_left (vanishesBelow_mul_left (vanishesBelow_add
    (vanishesBelow_mul_succ_left ha hb)
    (vanishesBelow_neg (vanishesBelow_mul_succ_right hb ha))) _) _

private def magnusVanishesSubgroup (X : Type*) (n : ℕ) : Subgroup (FreeGroup X) where
  carrier := {g : FreeGroup X | VanishesBelow n
    ((((magnusHom ℤ g : MagnusUnitGroup X) : (TauCeti.WordSeries X ℤ)ˣ) :
      TauCeti.WordSeries X ℤ) - 1)}
  one_mem' := by
    change VanishesBelow n
      ((((magnusHom ℤ 1 : MagnusUnitGroup X) : (TauCeti.WordSeries X ℤ)ˣ) :
        TauCeti.WordSeries X ℤ) - 1)
    intro w _
    simp
  mul_mem' := by
    intro a b ha hb
    change VanishesBelow n
      ((((magnusHom ℤ (a * b) : MagnusUnitGroup X) : (TauCeti.WordSeries X ℤ)ˣ) :
        TauCeti.WordSeries X ℤ) - 1)
    rw [_root_.map_mul, Subgroup.coe_mul]
    exact vanishesBelow_mul_sub_one ha hb
  inv_mem' := by
    intro a ha
    change VanishesBelow n
      ((((magnusHom ℤ a⁻¹ : MagnusUnitGroup X) : (TauCeti.WordSeries X ℤ)ˣ) :
        TauCeti.WordSeries X ℤ) - 1)
    rw [_root_.map_inv, Subgroup.coe_inv]
    exact vanishesBelow_inv_sub_one ha

private lemma lowerCentralSeries_le_magnusVanishesSubgroup (X : Type*) (n : ℕ) :
    (⊤ : Subgroup (FreeGroup X)).lowerCentralSeries n ≤ magnusVanishesSubgroup X n := by
  induction n with
  | zero =>
    intro g _
    exact vanishesBelow_zero_sub_one (constantCoeff_coe_magnusUnitSubgroup _)
  | succ n ih =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro a ha b _
    change VanishesBelow (n + 1)
      ((((magnusHom ℤ ⁅a, b⁆ : MagnusUnitGroup X) : (TauCeti.WordSeries X ℤ)ˣ) :
        TauCeti.WordSeries X ℤ) - 1)
    rw [map_commutatorElement]
    exact vanishesBelow_commutator_sub_one (ih ha)
      (vanishesBelow_zero_sub_one (constantCoeff_coe_magnusUnitSubgroup _))

/-- For any alphabet `X`, the `ω₀`-th term of the transfinite lower central series of
`FreeGroup X` is trivial. -/
@[simp]
theorem transfiniteLowerCentral_omega0 (X : Type*) :
    (⊤ : Subgroup (FreeGroup X)).transfiniteLowerCentral Ordinal.omega0 = ⊥ := by
  classical
  rw [Subgroup.transfiniteLowerCentral_omega0, Subgroup.eq_bot_iff_forall]
  intro g hg
  rw [Subgroup.mem_iInf] at hg
  obtain ⟨s, hs, rfl⟩ := exists_isSyllableNormal g
  rcases s with _ | ⟨⟨x, e⟩, s'⟩
  · exact syllableProd_nil
  · exfalso
    have hvan := lowerCentralSeries_le_magnusVanishesSubgroup X (((x, e) :: s').length)
      (hg ((x, e) :: s').length)
    have hcoeff0 := hvan (FreeMonoid.ofList (((x, e) :: s').map Prod.fst)) (by simp)
    rw [sub_eq_add_neg, coeff_add, coeff_neg, coeff_one] at hcoeff0
    have hne1 : FreeMonoid.ofList (((x, e) :: s').map Prod.fst) ≠ 1 := by
      intro h1
      have hlen := congrArg (fun u : FreeMonoid X ↦ u.toList.length) h1
      simp at hlen
    rw [ite_eq_right hne1, neg_zero, add_zero] at hcoeff0
    have hcarrier := coeff_magnusHom_int_syllableProd_carrier hs
    have hprod_ne : (((x, e) :: s').map Prod.snd).prod ≠ 0 :=
      List.prod_ne_zero fun h0 ↦ by
        obtain ⟨a, ha, ha0⟩ := List.mem_map.mp h0
        exact (isSyllableNormal_iff.mp hs).1 a ha ha0
    exact hprod_ne (hcarrier.symm.trans hcoeff0)

/-- Every free group `FreeGroup X` is transfinitely nilpotent (of length at most `ω₀`). -/
instance instIsTransfinitelyNilpotent (X : Type*) : Group.IsTransfinitelyNilpotent (FreeGroup X) :=
  ⟨⟨Ordinal.omega0, transfiniteLowerCentral_omega0 X⟩⟩

end MagnusIntersection

end FreeGroup

/-! ### `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness: `FreeGroup (Fin 2)` is transfinitely nilpotent yet not
nilpotent. -/
theorem FreeGroup.isTransfinitelyNilpotent_finTwo_and_not_isNilpotent :
    Group.IsTransfinitelyNilpotent (FreeGroup (Fin 2)) ∧
      ¬ Group.IsNilpotent (FreeGroup (Fin 2)) := by
  refine ⟨inferInstance, ?_⟩
  rw [FreeGroup.isNilpotent_iff_subsingleton]
  exact not_subsingleton (Fin 2)

/-- Negative `[Nontrivial]` sharpness witness: the simple alternating group `A₅` is not
transfinitely nilpotent. -/
theorem AlternatingGroup.not_isTransfinitelyNilpotent_finFive :
    ¬ Group.IsTransfinitelyNilpotent (alternatingGroup (Fin 5)) := by
  intro htn
  have hne : _root_.commutator (alternatingGroup (Fin 5)) ≠ ⊤ :=
    Group.IsTransfinitelyNilpotent.commutator_ne_top_of_nontrivial
  have hcomm_ne_bot : _root_.commutator (alternatingGroup (Fin 5)) ≠ ⊥ := by
    intro hbot
    rw [_root_.commutator_def, Subgroup.commutator_self_eq_bot_iff] at hbot
    have hcomm : IsMulCommutative (alternatingGroup (Fin 5)) :=
      ⟨⟨fun a b ↦ congrArg Subtype.val (hbot.is_comm.comm ⟨a, trivial⟩ ⟨b, trivial⟩)⟩⟩
    have hcard : Nat.card (Fin 5) ≤ 3 :=
      (alternatingGroup.isMulCommutative_iff_card_le_three (α := Fin 5)).mp hcomm
    simp at hcard
  have : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup (by simp)
  rcases Subgroup.Normal.eq_bot_or_eq_top (_root_.commutator (alternatingGroup (Fin 5))) with
    hbot | htop
  · exact hcomm_ne_bot hbot
  · exact hne htop

end Witnesses

