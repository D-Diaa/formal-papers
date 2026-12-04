module

public import PaperLib.Combinatorics.MatroidHodge.FanBundle
public import PaperLib.Combinatorics.MatroidHodge.FanSubdiv
public import PaperLib.Combinatorics.MatroidHodge.FanGysin
public import PaperLib.Combinatorics.MatroidHodge.FanKahler

/-!
# Kähler Closure under `ℙ¹`-Bundles and 2-Cone Stellar Subdivisions

This module proves that `SimplicialFan.FullKahler` is preserved by:
1. Projective line bundles (`SimplicialFan.FullKahler.p1Bundle`), via signature homotopy on
   `QuadExt` from the trivial product bundle `B.prod projLineFan`.
2. 2-cone stellar subdivisions (`SimplicialFan.FullKahler.subdiv`), via the Gysin orthogonal
   decomposition (`FanGysin`) and ample-cone propagation.
-/

@[expose] public section

open BigOperators Finset GradedAlgebra

namespace SimplicialFan

section BlowupClosure

/-- Poincaré duality on `QuadExt A q` inherited from `(A, 𝒜, d, deg)` with `𝒜 (d + 1) = ⊥`. -/
private lemma satisfiesPoincareDuality_quadExt {A : Type*} [CommRing A] [Algebra ℝ A]
    (𝒜 : ℕ → Submodule ℝ A) [SetLike.GradedMonoid 𝒜] {d : ℕ}
    (hvan : 𝒜 (d + 1) = ⊥) {deg : 𝒜 d →ₗ[ℝ] ℝ}
    (hPD : SatisfiesPoincareDuality 𝒜 d deg) {q : A} (hq : q ∈ 𝒜 2) :
    let _ : SetLike.GradedMonoid (QuadExt.piece 𝒜 q) := QuadExt.piece_gradedMonoid hq
    SatisfiesPoincareDuality (QuadExt.piece 𝒜 q) (d + 1)
      ({ toFun := fun x ↦ deg ⟨x.1.snd, x.2.2⟩
         map_add' := fun x y ↦ by rw [← map_add]; rfl
         map_smul' := fun r x ↦ by rw [RingHom.id_apply, ← map_smul]; rfl } :
        QuadExt.piece 𝒜 q (d + 1) →ₗ[ℝ] ℝ) := by
  let _ : SetLike.GradedMonoid (QuadExt.piece 𝒜 q) := QuadExt.piece_gradedMonoid hq
  let degQ : QuadExt.piece 𝒜 q (d + 1) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ deg ⟨x.1.snd, x.2.2⟩
      map_add' := fun x y ↦ by rw [← map_add]; rfl
      map_smul' := fun r x ↦ by rw [RingHom.id_apply, ← map_smul]; rfl }
  rw [satisfiesPoincareDuality_iff]
  intro k hk
  cases k with
  | zero =>
    constructor
    · intro x₁ x₂ hEq
      have h0 : poincarePairing 𝒜 d deg 0 (Nat.zero_le d) ⟨x₁.1.fst, x₁.2.1⟩ =
          poincarePairing 𝒜 d deg 0 (Nat.zero_le d) ⟨x₂.1.fst, x₂.2.1⟩ := by
        ext b
        have hb := LinearMap.congr_fun hEq ⟨⟨0, b.1⟩, (𝒜 (d + 1)).zero_mem, by simp⟩
        simp only [poincarePairing_apply, LinearMap.coe_mk, AddHom.coe_mk] at hb ⊢
        convert hb using 2 <;> (apply Subtype.ext; simp [x₁.2.2, x₂.2.2])
      have hfst := congrArg Subtype.val ((hPD 0 (Nat.zero_le d)).1 h0)
      exact Subtype.ext (QuadExt.ext hfst (x₁.2.2.trans x₂.2.2.symm))
    · intro φ
      let φ₀ : 𝒜 (d - 0) →ₗ[ℝ] ℝ :=
        { toFun := fun b ↦ φ ⟨⟨0, b.1⟩, (𝒜 (d + 1)).zero_mem, by simp⟩
          map_add' := fun b₁ b₂ ↦ by
            rw [← map_add]; congr 1; apply Subtype.ext; exact QuadExt.ext (add_zero 0).symm rfl
          map_smul' := fun r b ↦ by
            rw [RingHom.id_apply, ← map_smul]; congr 1; apply Subtype.ext
            exact QuadExt.ext (smul_zero r).symm rfl }
      obtain ⟨a, ha⟩ := (hPD 0 (Nat.zero_le d)).2 φ₀
      refine ⟨⟨⟨a.1, 0⟩, a.2, rfl⟩, ?_⟩
      ext y
      have hyfst : y.1.fst = 0 := by
        have hm := y.2.1
        rw [hvan, Submodule.mem_bot] at hm; exact hm
      have h1 := LinearMap.congr_fun ha ⟨y.1.snd, by simpa using y.2.2⟩
      simp only [poincarePairing_apply, φ₀, LinearMap.coe_mk, AddHom.coe_mk] at h1 ⊢
      have hyeq : (⟨⟨0, y.1.snd⟩, (𝒜 (d + 1)).zero_mem, y.2.2⟩ : QuadExt.piece 𝒜 q (d + 1)) = y :=
        Subtype.ext (QuadExt.ext hyfst.symm rfl)
      rw [hyeq] at h1
      rw [← h1]; congr 1; apply Subtype.ext; simp
  | succ m =>
    by_cases htop : m = d
    · subst m
      have hmem0 : ∀ x : QuadExt A q,
          x ∈ QuadExt.piece 𝒜 q (d + 1 - (d + 1)) ↔ x.fst ∈ 𝒜 0 ∧ x.snd = 0 := fun x ↦ by
        rw [Nat.sub_self, QuadExt.mem_piece_zero]
      constructor
      · intro x₁ x₂ hEq
        have hfst1 : x₁.1.fst = 0 := by
          have hm := x₁.2.1; rw [hvan, Submodule.mem_bot] at hm; exact hm
        have hfst2 : x₂.1.fst = 0 := by
          have hm := x₂.2.1; rw [hvan, Submodule.mem_bot] at hm; exact hm
        have h0 : poincarePairing 𝒜 d deg d le_rfl ⟨x₁.1.snd, x₁.2.2⟩ =
            poincarePairing 𝒜 d deg d le_rfl ⟨x₂.1.snd, x₂.2.2⟩ := by
          ext b
          have hb := LinearMap.congr_fun hEq
            ⟨⟨b.1, 0⟩, (hmem0 _).mpr ⟨by simpa using b.2, rfl⟩⟩
          simp only [poincarePairing_apply, LinearMap.coe_mk, AddHom.coe_mk] at hb ⊢
          convert hb using 2 <;> (apply Subtype.ext; simp [hfst1, hfst2])
        have hsnd := congrArg Subtype.val ((hPD d le_rfl).1 h0)
        exact Subtype.ext (QuadExt.ext (hfst1.trans hfst2.symm) hsnd)
      · intro φ
        let φ₀ : 𝒜 (d - d) →ₗ[ℝ] ℝ :=
          { toFun := fun b ↦ φ ⟨⟨b.1, 0⟩, (hmem0 _).mpr ⟨by simpa using b.2, rfl⟩⟩
            map_add' := fun b₁ b₂ ↦ by
              rw [← map_add]; congr 1; apply Subtype.ext; exact QuadExt.ext rfl (add_zero 0).symm
            map_smul' := fun r b ↦ by
              rw [RingHom.id_apply, ← map_smul]; congr 1; apply Subtype.ext
              exact QuadExt.ext rfl (smul_zero r).symm }
        obtain ⟨b, hb⟩ := (hPD d le_rfl).2 φ₀
        refine ⟨⟨⟨0, b.1⟩, (𝒜 (d + 1)).zero_mem, b.2⟩, ?_⟩
        ext y
        have hy := (hmem0 y.1).mp y.2
        have h1 := LinearMap.congr_fun hb ⟨y.1.fst, by simpa using hy.1⟩
        simp only [poincarePairing_apply, φ₀, LinearMap.coe_mk, AddHom.coe_mk] at h1 ⊢
        have hyeq : (⟨⟨y.1.fst, 0⟩, (hmem0 _).mpr ⟨hy.1, rfl⟩⟩ :
            QuadExt.piece 𝒜 q (d + 1 - (d + 1))) = y :=
          Subtype.ext (QuadExt.ext rfl hy.2.symm)
        rw [hyeq] at h1
        rw [← h1]; congr 1; apply Subtype.ext; simp
    · have hm : m < d := by omega
      have hdm : d + 1 - (m + 1) = (d - m - 1) + 1 := by omega
      have hmem_iff : ∀ x : QuadExt A q,
          x ∈ QuadExt.piece 𝒜 q (d + 1 - (m + 1)) ↔
            x.fst ∈ 𝒜 (d - m) ∧ x.snd ∈ 𝒜 (d - (m + 1)) := fun x ↦ by
        rw [hdm, QuadExt.mem_piece_succ,
          show (d - m - 1) + 1 = d - m by omega, show d - m - 1 = d - (m + 1) by omega]
      constructor
      · intro x₁ x₂ hEq
        have h0A : poincarePairing 𝒜 d deg (m + 1) (by omega) ⟨x₁.1.fst, x₁.2.1⟩ =
            poincarePairing 𝒜 d deg (m + 1) (by omega) ⟨x₂.1.fst, x₂.2.1⟩ := by
          ext b
          have hb := LinearMap.congr_fun hEq
            ⟨⟨0, b.1⟩, (hmem_iff _).mpr ⟨(𝒜 (d - m)).zero_mem, b.2⟩⟩
          simp only [poincarePairing_apply, LinearMap.coe_mk, AddHom.coe_mk] at hb ⊢
          convert hb using 2 <;> (apply Subtype.ext; simp)
        have h0B : poincarePairing 𝒜 d deg m hm.le ⟨x₁.1.snd, x₁.2.2⟩ =
            poincarePairing 𝒜 d deg m hm.le ⟨x₂.1.snd, x₂.2.2⟩ := by
          ext a
          have ha := LinearMap.congr_fun hEq
            ⟨⟨a.1, 0⟩, (hmem_iff _).mpr ⟨a.2, (𝒜 (d - (m + 1))).zero_mem⟩⟩
          simp only [poincarePairing_apply, LinearMap.coe_mk, AddHom.coe_mk] at ha ⊢
          convert ha using 2 <;> (apply Subtype.ext; simp)
        exact Subtype.ext (QuadExt.ext
          (congrArg Subtype.val ((hPD (m + 1) (by omega)).1 h0A))
          (congrArg Subtype.val ((hPD m hm.le).1 h0B)))
      · intro φ
        let φA : 𝒜 (d - (m + 1)) →ₗ[ℝ] ℝ :=
          { toFun := fun b ↦ φ ⟨⟨0, b.1⟩, (hmem_iff _).mpr ⟨(𝒜 (d - m)).zero_mem, b.2⟩⟩
            map_add' := fun b₁ b₂ ↦ by
              rw [← map_add]; congr 1; apply Subtype.ext; exact QuadExt.ext (add_zero 0).symm rfl
            map_smul' := fun r b ↦ by
              rw [RingHom.id_apply, ← map_smul]; congr 1; apply Subtype.ext
              exact QuadExt.ext (smul_zero r).symm rfl }
        let φB : 𝒜 (d - m) →ₗ[ℝ] ℝ :=
          { toFun := fun a ↦ φ ⟨⟨a.1, 0⟩, (hmem_iff _).mpr ⟨a.2, (𝒜 (d - (m + 1))).zero_mem⟩⟩
            map_add' := fun a₁ a₂ ↦ by
              rw [← map_add]; congr 1; apply Subtype.ext; exact QuadExt.ext rfl (add_zero 0).symm
            map_smul' := fun r a ↦ by
              rw [RingHom.id_apply, ← map_smul]; congr 1; apply Subtype.ext
              exact QuadExt.ext rfl (smul_zero r).symm }
        obtain ⟨a, ha⟩ := (hPD (m + 1) (by omega)).2 φA
        obtain ⟨b, hb⟩ := (hPD m hm.le).2 φB
        refine ⟨⟨⟨a.1, b.1⟩, a.2, b.2⟩, ?_⟩
        ext y
        have hy := (hmem_iff y.1).mp y.2
        have hy_split : y =
            ⟨⟨y.1.fst, 0⟩, (hmem_iff _).mpr ⟨hy.1, (𝒜 (d - (m + 1))).zero_mem⟩⟩ +
            ⟨⟨0, y.1.snd⟩, (hmem_iff _).mpr ⟨(𝒜 (d - m)).zero_mem, hy.2⟩⟩ :=
          Subtype.ext (QuadExt.ext (add_zero _).symm (zero_add _).symm)
        have h1 := LinearMap.congr_fun ha ⟨y.1.snd, hy.2⟩
        have h2 := LinearMap.congr_fun hb ⟨y.1.fst, hy.1⟩
        simp only [poincarePairing_apply, φA, φB, LinearMap.coe_mk, AddHom.coe_mk] at h1 h2 ⊢
        have hadd : deg ⟨a.1 * y.1.snd + b.1 * y.1.fst,
              (𝒜 d).add_mem (mul_mem_top_of_le 𝒜 d (by omega) a.2 hy.2)
                (mul_mem_top_of_le 𝒜 d hm.le b.2 hy.1)⟩ =
            deg ⟨a.1 * y.1.snd, mul_mem_top_of_le 𝒜 d (by omega) a.2 hy.2⟩ +
            deg ⟨b.1 * y.1.fst, mul_mem_top_of_le 𝒜 d hm.le b.2 hy.1⟩ := by
          rw [← map_add]; congr 1
        change deg ⟨a.1 * y.1.snd + b.1 * y.1.fst,
            (𝒜 d).add_mem (mul_mem_top_of_le 𝒜 d (by omega) a.2 hy.2)
              (mul_mem_top_of_le 𝒜 d hm.le b.2 hy.1)⟩ = φ y
        rw [hadd, h1, h2, ← map_add]
        congr 1; exact (add_comm _ _).trans hy_split.symm

/-- Polynomial curve in a real algebra, used for continuity of the `ℙ¹`-bundle homotopy. -/
private def IsPolyCurve {A : Type*} [CommRing A] [Algebra ℝ A] (F : ℝ → A) : Prop :=
  ∃ (N : ℕ) (c : ℕ → A), ∀ t : ℝ, F t = ∑ i ∈ Finset.range N, t ^ i • c i

private lemma isPolyCurve_const {A : Type*} [CommRing A] [Algebra ℝ A] (a : A) :
    IsPolyCurve (fun _ : ℝ ↦ a) :=
  ⟨1, fun _ ↦ a, fun _ ↦ by simp⟩

private lemma isPolyCurve_add {A : Type*} [CommRing A] [Algebra ℝ A] {F G : ℝ → A}
    (hF : IsPolyCurve F) (hG : IsPolyCurve G) : IsPolyCurve (fun t ↦ F t + G t) := by
  obtain ⟨N₁, c₁, h₁⟩ := hF
  obtain ⟨N₂, c₂, h₂⟩ := hG
  let N := max N₁ N₂
  refine ⟨N, fun i ↦ (if i < N₁ then c₁ i else 0) + (if i < N₂ then c₂ i else 0), fun t ↦ ?_⟩
  have hL : F t = ∑ i ∈ Finset.range N, t ^ i • (if i < N₁ then c₁ i else 0) := by
    rw [h₁ t]
    trans ∑ i ∈ Finset.range N₁, t ^ i • (if i < N₁ then c₁ i else 0)
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi; simp [hi]
    · exact Finset.sum_subset (Finset.range_mono (le_max_left N₁ N₂)) fun i _ hi ↦ by
        rw [Finset.mem_range] at hi; simp [hi]
  have hR : G t = ∑ i ∈ Finset.range N, t ^ i • (if i < N₂ then c₂ i else 0) := by
    rw [h₂ t]
    trans ∑ i ∈ Finset.range N₂, t ^ i • (if i < N₂ then c₂ i else 0)
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi; simp [hi]
    · exact Finset.sum_subset (Finset.range_mono (le_max_right N₁ N₂)) fun i _ hi ↦ by
        rw [Finset.mem_range] at hi; simp [hi]
  dsimp only
  rw [hL, hR, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (smul_add _ _ _).symm

private lemma isPolyCurve_mul_const {A : Type*} [CommRing A] [Algebra ℝ A] {F : ℝ → A}
    (hF : IsPolyCurve F) (a : A) : IsPolyCurve (fun t ↦ F t * a) := by
  obtain ⟨N, c, h⟩ := hF
  refine ⟨N, fun i ↦ c i * a, fun t ↦ ?_⟩
  dsimp only
  rw [h t, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ smul_mul_assoc _ _ _

private lemma isPolyCurve_const_mul {A : Type*} [CommRing A] [Algebra ℝ A] (a : A) {F : ℝ → A}
    (hF : IsPolyCurve F) : IsPolyCurve (fun t ↦ a * F t) := by
  obtain ⟨N, c, h⟩ := hF
  refine ⟨N, fun i ↦ a * c i, fun t ↦ ?_⟩
  dsimp only
  rw [h t, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_smul_comm _ _ _

private lemma isPolyCurve_sq_smul {A : Type*} [CommRing A] [Algebra ℝ A] {F : ℝ → A}
    (hF : IsPolyCurve F) : IsPolyCurve (fun t ↦ (t ^ 2) • F t) := by
  obtain ⟨N, c, h⟩ := hF
  refine ⟨N + 2, fun i ↦ if 2 ≤ i then c (i - 2) else 0, fun t ↦ ?_⟩
  dsimp only
  rw [h t, Finset.smul_sum]
  have hshift : (∑ i ∈ Finset.range (N + 2), t ^ i • (if 2 ≤ i then c (i - 2) else 0)) =
      ∑ j ∈ Finset.range N, t ^ (j + 2) • c j := by
    rw [show N + 2 = 2 + N by omega, Finset.sum_range_add]
    have h0 : ∑ i ∈ Finset.range 2, t ^ i • (if 2 ≤ i then c (i - 2) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        simp only [Finset.mem_range] at hi
        simp [show ¬(2 ≤ i) by omega]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [add_comm]
  rw [hshift]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, ← pow_add, add_comm]

private lemma isPolyCurve_quadExt_pow {A : Type*} [CommRing A] [Algebra ℝ A]
    (q a b : A) (n : ℕ) :
    IsPolyCurve (fun t : ℝ ↦ ((⟨a, b⟩ : QuadExt A ((t ^ 2) • q)) ^ n).fst) ∧
    IsPolyCurve (fun t : ℝ ↦ ((⟨a, b⟩ : QuadExt A ((t ^ 2) • q)) ^ n).snd) := by
  induction n with
  | zero =>
    exact ⟨isPolyCurve_const 1, isPolyCurve_const 0⟩
  | succ m ih =>
    constructor
    · have hEq : (fun t : ℝ ↦ ((⟨a, b⟩ : QuadExt A ((t ^ 2) • q)) ^ (m + 1)).fst) =
          fun t ↦ ((⟨a, b⟩ : QuadExt A ((t ^ 2) • q)) ^ m).fst * a +
            (t ^ 2) • (q * (((⟨a, b⟩ : QuadExt A ((t ^ 2) • q)) ^ m).snd * b)) := by
        ext t
        rw [pow_succ (⟨a, b⟩ : QuadExt A ((t ^ 2) • q)) m]
        change ((⟨a, b⟩ : QuadExt A ((t ^ 2) • q)) ^ m).fst * a +
            ((t ^ 2) • q) * (((⟨a, b⟩ : QuadExt A ((t ^ 2) • q)) ^ m).snd * b) = _
        rw [smul_mul_assoc]
      rw [hEq]
      exact isPolyCurve_add (isPolyCurve_mul_const ih.1 a)
        (isPolyCurve_sq_smul (isPolyCurve_const_mul q (isPolyCurve_mul_const ih.2 b)))
    · have hEq : (fun t : ℝ ↦ ((⟨a, b⟩ : QuadExt A ((t ^ 2) • q)) ^ (m + 1)).snd) =
          fun t ↦ ((⟨a, b⟩ : QuadExt A ((t ^ 2) • q)) ^ m).fst * b +
            ((⟨a, b⟩ : QuadExt A ((t ^ 2) • q)) ^ m).snd * a := by
        ext t; rw [pow_succ (⟨a, b⟩ : QuadExt A ((t ^ 2) • q)) m]; rfl
      rw [hEq]
      exact isPolyCurve_add (isPolyCurve_mul_const ih.1 b) (isPolyCurve_mul_const ih.2 a)

private lemma continuous_sum_real' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hEq : (fun t ↦ ∑ i ∈ insert a s, f i t) = fun t ↦ f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_linearMap_isPolyCurve {A : Type*} [CommRing A] [Algebra ℝ A]
    (φ : A →ₗ[ℝ] ℝ) {F : ℝ → A} (hF : IsPolyCurve F) :
    Continuous (fun t : ℝ ↦ φ (F t)) := by
  obtain ⟨N, c, h⟩ := hF
  have hEq : (fun t : ℝ ↦ φ (F t)) = fun t ↦ ∑ i ∈ Finset.range N, t ^ i * φ (c i) := by
    ext t; rw [h t, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  rw [hEq]
  exact continuous_sum_real' _ _ fun i _ ↦ (continuous_id.pow i).mul continuous_const

/-- **ℙ¹-Bundle Closure**: if `B` satisfies `FullKahler`, then `B.p1Bundle c` satisfies
`FullKahler` for every twist `c : V → ℝ`. -/
theorem FullKahler.p1Bundle {V : Type} [Fintype V] [DecidableEq V]
    {B : SimplicialFan V} {hB : B.IsBalanced} (hFK : B.FullKahler hB) (c : V → ℝ) :
    (B.p1Bundle c).FullKahler (hB.p1Bundle c) := by
  suffices haux : ∀ n {W : Type} [Fintype W] [DecidableEq W]
      {T : SimplicialFan W} {hT : T.IsBalanced},
      T.dim = n → T.FullKahler hT → ∀ c : W → ℝ, (T.p1Bundle c).FullKahler (hT.p1Bundle c) from
    haux B.dim rfl hFK c
  intro n
  induction n with
  | zero =>
    intro W _ _ T hT hd hT_FK c
    have hempty := isEmpty_of_dim_eq_zero T hd
    have hc0 : c = 0 := funext fun w ↦ hempty.elim w
    subst hc0
    exact (hT_FK.prod fullKahler_projLineFan).fanIso (p1BundleZeroIso T).symm
  | succ m ih =>
    intro W _ _ T hT hd hT_FK c
    let E := T.p1Bundle c
    let hE : E.IsBalanced := hT.p1Bundle c
    let q := p1BundleQ T c
    have hq_mem : q ∈ T.piece 2 := p1BundleQ_mem_two T c
    let _ : SetLike.GradedMonoid (QuadExt.piece T.piece q) := QuadExt.piece_gradedMonoid hq_mem
    -- (1) All stars of `E` satisfy `FullKahler`.
    have hstarE : ∀ x : W ⊕ Bool, (E.star x).FullKahler (hE.star x) := fun x ↦ by
      cases x with
      | inr b => exact hT_FK.fanIso (p1StarInrIso T c b).symm
      | inl v =>
        obtain ⟨c', ⟨e⟩⟩ := exists_p1StarInlIso T c v
        have hrec := ih (show (T.star v).dim = m by simp [hd]) (hT_FK.star v) c'
        exact hrec.fanIso e.symm
    -- (2) `E` satisfies Poincaré duality via `QuadExt`.
    let degQ : QuadExt.piece T.piece q (T.dim + 1) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ T.balancedDeg hT ⟨x.1.snd, x.2.2⟩
        map_add' := fun x y ↦ by rw [← map_add]; rfl
        map_smul' := fun r x ↦ by rw [RingHom.id_apply, ← map_smul]; rfl }
    have hPD_Q : SatisfiesPoincareDuality (QuadExt.piece T.piece q) (T.dim + 1) degQ :=
      satisfiesPoincareDuality_quadExt T.piece (T.piece_eq_bot_of_gt (Nat.lt_succ_self T.dim))
        hT_FK.poincare hq_mem
    have hPD_E : SatisfiesPoincareDuality E.piece E.dim (E.balancedDeg hE) := by
      have hdeg_eq : ∀ x : QuadExt.piece T.piece q (T.dim + 1),
          E.balancedDeg hE ⟨(p1BundleAlgEquiv T c).symm x.1,
            (p1BundleAlgEquiv_mem_piece T c).mpr
              (by rw [(p1BundleAlgEquiv T c).apply_symm_apply]; exact x.2)⟩ = degQ x := fun x ↦ by
        rw [balancedDeg_p1Bundle T c hT]
        change T.balancedDeg hT _ = T.balancedDeg hT _
        congr 1; apply Subtype.ext
        change ((p1BundleAlgEquiv T c) ((p1BundleAlgEquiv T c).symm x.1)).snd = x.1.snd
        rw [(p1BundleAlgEquiv T c).apply_symm_apply]
      have hmem_symm : ∀ k x, (p1BundleAlgEquiv T c).symm x ∈ E.piece k ↔
          x ∈ QuadExt.piece T.piece q k := fun k x ↦ by
        rw [p1BundleAlgEquiv_mem_piece, (p1BundleAlgEquiv T c).apply_symm_apply]
      exact satisfiesPoincareDuality_of_algEquiv (p1BundleAlgEquiv T c).symm hmem_symm hdeg_eq hPD_Q
    -- (3) Choose an ample class `h` on `T` and `s₁ > 0` so `π^* h + (t * s₁) • z` is ample for
    -- all `t ∈ (0, 1]`.
    obtain ⟨h, hh⟩ := hT_FK.exists_isAmple
    obtain ⟨s₀, hs₀_pos, hs₀_amp⟩ := hh.p1Bundle_add_smul c
    let s₁ : ℝ := s₀ / 2
    have hs₁_pos : 0 < s₁ := half_pos hs₀_pos
    let ℓ₁ : E.piece 1 := ⟨p1BundleBaseHom T c h.1 + s₁ • p1BundleZ T c,
      (E.piece 1).add_mem (p1BundleBaseHom_mem_piece T c h.2)
        ((E.piece 1).smul_mem s₁ (p1BundleZ_mem_one T c))⟩
    have hℓ₁_amp : E.IsAmple ℓ₁ := hs₀_amp s₁ hs₁_pos (half_lt_self hs₀_pos)
    have hHL₁ : SatisfiesHardLefschetz E.piece E.dim ℓ₁.2 :=
      satisfiesHardLefschetz_of_pd_starFullKahler hE hPD_E hstarE hℓ₁_amp
    -- Helper algebra equivalence `QuadExt T.ChowRing r₁ ≃ₐ[ℝ] QuadExt T.ChowRing r₂`
    -- when `r₁ = r₂`.
    let quadCast : ∀ {r₁ r₂ : T.ChowRing}, r₁ = r₂ →
        QuadExt T.ChowRing r₁ ≃ₐ[ℝ] QuadExt T.ChowRing r₂ := fun {r₁ r₂} hr ↦
      { toFun := fun x ↦ ⟨x.fst, x.snd⟩
        invFun := fun x ↦ ⟨x.fst, x.snd⟩
        left_inv := fun _ ↦ QuadExt.ext rfl rfl
        right_inv := fun _ ↦ QuadExt.ext rfl rfl
        map_mul' := fun x y ↦ QuadExt.ext (by simp [hr]) rfl
        map_add' := fun _ _ ↦ QuadExt.ext rfl rfl
        commutes' := fun _ ↦ QuadExt.ext rfl rfl }
    have hquadCast_mem : ∀ {r₁ r₂ : T.ChowRing} (hr : r₁ = r₂) (k : ℕ)
        (x : QuadExt T.ChowRing r₁),
        quadCast hr x ∈ QuadExt.piece T.piece r₂ k ↔ x ∈ QuadExt.piece T.piece r₁ k :=
      fun _ k _ ↦ by cases k <;> rfl
    -- (4) At `t = 0`, `QuadExt T.ChowRing 0` corresponds to `T.prod projLineFan` with ample class
    -- `prodClass h (s₁ • x_true)`, so satisfies `SatisfiesKahlerPackage`.
    have hq0 : p1BundleQ T 0 = 0 := by
      change (1 / 4 : ℝ) • (∑ v : W, (0 : W → ℝ) v • T.rayClass v) ^ 2 = 0
      simp
    let _ : SetLike.GradedMonoid (QuadExt.piece T.piece (0 : T.ChowRing)) :=
      QuadExt.piece_gradedMonoid (T.piece 2).zero_mem
    let deg0 : QuadExt.piece T.piece (0 : T.ChowRing) (T.dim + 1) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ T.balancedDeg hT ⟨x.1.snd, x.2.2⟩
        map_add' := fun x y ↦ by rw [← map_add]; rfl
        map_smul' := fun r x ↦ by rw [RingHom.id_apply, ← map_smul]; rfl }
    let w0 : QuadExt.piece T.piece (0 : T.ChowRing) 1 :=
      ⟨⟨h.1, s₁ • (1 : T.ChowRing)⟩, h.2, (T.piece 0).smul_mem s₁ SetLike.GradedOne.one_mem⟩
    have hKP0 : SatisfiesKahlerPackage (QuadExt.piece T.piece (0 : T.ChowRing)) (T.dim + 1)
        deg0 w0.2 := by
      let hP : projLineFan.piece 1 :=
        s₁ • ⟨projLineFan.rayClass true, projLineFan.rayClass_mem_one true⟩
      have hhP : projLineFan.IsAmple hP := isAmple_projLineFan_rayClass.smul_of_pos hs₁_pos
      have hKP_prod := GradedAlgebra.satisfiesKahlerPackage_prod hT isBalanced_projLineFan
        (hT_FK.kahler hh) (fullKahler_projLineFan.kahler hhP)
      have hKP_b0 := satisfiesKahlerPackage_fanIso (p1BundleZeroIso T).symm
        (hT.prod isBalanced_projLineFan) (hT.p1Bundle 0) hKP_prod
      have hℓ_b0 : ((p1BundleZeroIso T).symm.pieceEquiv 1 (prodClass h hP)).1 =
          p1BundleBaseHom T 0 h.1 + s₁ • p1BundleZ T 0 := by
        change (p1BundleZeroIso T).symm.chowEquiv (prodInlHom T projLineFan h.1 +
          prodInrHom T projLineFan (s₁ • projLineFan.rayClass true)) = _
        rw [map_add, map_smul, map_smul]
        congr 1
        · obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective h.1
          rw [← hp]
          clear hp
          induction p using MvPolynomial.induction_on with
          | C r =>
            rw [T.mk_C_eq_algebraMap, AlgHom.commutes, AlgEquiv.commutes, AlgHom.commutes]
          | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
          | mul_X p₁ v ih =>
            rw [map_mul, map_mul, map_mul, map_mul, ih]
            congr 1
            change (p1BundleZeroIso T).symm.chowEquiv
                (prodInlHom T projLineFan (T.rayClass v)) =
              p1BundleBaseHom T 0 (T.rayClass v)
            rw [prodInlHom_rayClass, (p1BundleZeroIso T).symm.chowEquiv_rayClass,
              p1BundleBaseHom_rayClass]
            rfl
        · congr 1
          rw [prodInrHom_rayClass, (p1BundleZeroIso T).symm.chowEquiv_rayClass]
          change (T.p1Bundle 0).rayClass (Sum.inr true) = p1BundleZ T 0
          have h1 := p1Bundle_rayClass_inr_true_eq T 0
          have hc0 : p1BundleC1 T 0 = 0 := by
            change ∑ v : W, (0 : W → ℝ) v • T.rayClass v = 0
            simp
          rw [hc0, map_zero, smul_zero, sub_zero] at h1
          exact h1
      have hmem0 : ∀ k x, (p1BundleAlgEquiv T 0 x : QuadExt T.ChowRing (p1BundleQ T 0)) ∈
          QuadExt.piece T.piece (p1BundleQ T 0) k ↔ x ∈ (T.p1Bundle 0).piece k := fun k x ↦
        (p1BundleAlgEquiv_mem_piece T 0).symm
      let _ : SetLike.GradedMonoid (QuadExt.piece T.piece (p1BundleQ T 0)) :=
        QuadExt.piece_gradedMonoid (p1BundleQ_mem_two T 0)
      let deg0' : QuadExt.piece T.piece (p1BundleQ T 0) (T.dim + 1) →ₗ[ℝ] ℝ :=
        { toFun := fun x ↦ T.balancedDeg hT ⟨x.1.snd, x.2.2⟩
          map_add' := fun x y ↦ by rw [← map_add]; rfl
          map_smul' := fun r x ↦ by rw [RingHom.id_apply, ← map_smul]; rfl }
      have hdeg0' : ∀ x : (T.p1Bundle 0).piece (T.dim + 1),
          deg0' ⟨p1BundleAlgEquiv T 0 x.1, (hmem0 _ _).mpr x.2⟩ =
            (T.p1Bundle 0).balancedDeg (hT.p1Bundle 0) x := fun x ↦
        (balancedDeg_p1Bundle T 0 hT x).symm
      have hℓ0' : p1BundleAlgEquiv T 0
          ((p1BundleZeroIso T).symm.pieceEquiv 1 (prodClass h hP)).1 =
          ⟨h.1, s₁ • (1 : T.ChowRing)⟩ := by
        rw [hℓ_b0, map_add, map_smul, p1BundleAlgEquiv_baseHom, p1BundleAlgEquiv_p1BundleZ]
        apply QuadExt.ext <;> simp
      have hKP0' : SatisfiesKahlerPackage (QuadExt.piece T.piece (p1BundleQ T 0)) (T.dim + 1)
          deg0' (show (⟨h.1, s₁ • (1 : T.ChowRing)⟩ : QuadExt T.ChowRing (p1BundleQ T 0)) ∈
            QuadExt.piece T.piece (p1BundleQ T 0) 1 from
              ⟨h.2, (T.piece 0).smul_mem s₁ SetLike.GradedOne.one_mem⟩) :=
        satisfiesKahlerPackage_of_algEquiv (p1BundleAlgEquiv T 0) hmem0 hdeg0' hℓ0' hKP_b0
      exact satisfiesKahlerPackage_of_algEquiv (quadCast hq0) (hquadCast_mem hq0)
        (fun _ ↦ rfl) (QuadExt.ext rfl rfl) hKP0'
    -- (5) Signature homotopy along `t ↦ QuadExt T.ChowRing ((t^2) • q)` for `t ∈ [0, 1]`.
    have hvan0 : QuadExt.piece T.piece (0 : T.ChowRing) (T.dim + 1 + 1) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      have h1 : x.fst = 0 := by
        have hm := hx.1
        rw [T.piece_eq_bot_of_gt (by omega), Submodule.mem_bot] at hm; exact hm
      have h2 : x.snd = 0 := by
        have hm := hx.2
        rw [T.piece_eq_bot_of_gt (Nat.lt_succ_self T.dim), Submodule.mem_bot] at hm; exact hm
      exact QuadExt.ext h1 h2
    have hvanQ : QuadExt.piece T.piece q (T.dim + 1 + 1) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      have h1 : x.fst = 0 := by
        have hm := hx.1
        rw [T.piece_eq_bot_of_gt (by omega), Submodule.mem_bot] at hm; exact hm
      have h2 : x.snd = 0 := by
        have hm := hx.2
        rw [T.piece_eq_bot_of_gt (Nat.lt_succ_self T.dim), Submodule.mem_bot] at hm; exact hm
      exact QuadExt.ext h1 h2
    let w1 : QuadExt.piece T.piece q 1 :=
      ⟨⟨h.1, s₁ • (1 : T.ChowRing)⟩, h.2, (T.piece 0).smul_mem s₁ SetLike.GradedOne.one_mem⟩
    have hℓ₁_img : p1BundleAlgEquiv T c ℓ₁.1 = w1.1 := by
      change p1BundleAlgEquiv T c (p1BundleBaseHom T c h.1 + s₁ • p1BundleZ T c) = _
      rw [map_add, map_smul, p1BundleAlgEquiv_baseHom, p1BundleAlgEquiv_p1BundleZ]
      apply QuadExt.ext <;> simp [w1]
    have hHL_Q1 : SatisfiesHardLefschetz (QuadExt.piece T.piece q) (T.dim + 1) w1.2 :=
      satisfiesHardLefschetz_of_algEquiv (p1BundleAlgEquiv T c)
        (fun _ _ ↦ (p1BundleAlgEquiv_mem_piece T c).symm) hℓ₁_img hHL₁
    -- Extend `T.balancedDeg hT` to a linear functional `φ : T.ChowRing →ₗ[ℝ] ℝ` for continuity.
    obtain ⟨Wc, hWc⟩ := Submodule.exists_isCompl (T.piece T.dim)
    let φ : T.ChowRing →ₗ[ℝ] ℝ :=
      (T.balancedDeg hT).comp (Submodule.projectionOnto (T.piece T.dim) Wc hWc)
    have hφ_eq : ∀ z : T.piece T.dim, φ z.1 = T.balancedDeg hT z := fun z ↦ by
      simp only [φ, LinearMap.comp_apply]
      rw [Submodule.projectionOnto_apply_left hWc z]
    -- Helper: `(u^n * (v * w)).snd` depends only on the parameter `r` up to equality.
    have hquad_snd_eq : ∀ {r₁ r₂ : T.ChowRing}, r₁ = r₂ →
        ∀ (u v w : T.ChowRing × T.ChowRing) (n : ℕ),
          (((⟨u.1, u.2⟩ : QuadExt T.ChowRing r₁) ^ n) * (⟨v.1, v.2⟩ * ⟨w.1, w.2⟩)).snd =
            (((⟨u.1, u.2⟩ : QuadExt T.ChowRing r₂) ^ n) * (⟨v.1, v.2⟩ * ⟨w.1, w.2⟩)).snd := by
      rintro r₁ _ rfl _ _ _ _; rfl
    -- Compare signatures of `lefschetzBilin` at `t = 1` and `t = 0` for each `2 * k ≤ T.dim + 1`.
    have hsig : ∀ (k : ℕ) (hk : 2 * k ≤ T.dim + 1),
        sigPos (lefschetzBilin (QuadExt.piece T.piece q) (T.dim + 1)
            degQ w1.2 k hk).toQuadraticMap =
          sigPos (lefschetzBilin (QuadExt.piece T.piece (0 : T.ChowRing)) (T.dim + 1) deg0
            w0.2 k hk).toQuadraticMap ∧
        sigNeg (lefschetzBilin (QuadExt.piece T.piece q) (T.dim + 1)
            degQ w1.2 k hk).toQuadraticMap =
          sigNeg (lefschetzBilin (QuadExt.piece T.piece (0 : T.ChowRing)) (T.dim + 1) deg0
            w0.2 k hk).toQuadraticMap := by
      intro k hk
      let ePiece : ∀ (r : T.ChowRing),
          QuadExt.piece T.piece q k ≃ₗ[ℝ] QuadExt.piece T.piece r k := fun r ↦
          { toFun := fun x ↦ ⟨⟨x.1.fst, x.1.snd⟩, by
              cases k with
              | zero => exact x.2
              | succ j => exact x.2⟩
            invFun := fun x ↦ ⟨⟨x.1.fst, x.1.snd⟩, by
              cases k with
              | zero => exact x.2
              | succ j => exact x.2⟩
            left_inv := fun x ↦ Subtype.ext (QuadExt.ext rfl rfl)
            right_inv := fun x ↦ Subtype.ext (QuadExt.ext rfl rfl)
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }
      let Bt : ℝ → LinearMap.BilinForm ℝ (QuadExt.piece T.piece q k) := fun t ↦
        let _ : SetLike.GradedMonoid (QuadExt.piece T.piece ((t ^ 2) • q)) :=
          QuadExt.piece_gradedMonoid ((T.piece 2).smul_mem (t ^ 2) hq_mem)
        let degt : QuadExt.piece T.piece ((t ^ 2) • q) (T.dim + 1) →ₗ[ℝ] ℝ :=
          { toFun := fun x ↦ T.balancedDeg hT ⟨x.1.snd, x.2.2⟩
            map_add' := fun x y ↦ by rw [← map_add]; rfl
            map_smul' := fun r x ↦ by rw [RingHom.id_apply, ← map_smul]; rfl }
        let wt : QuadExt.piece T.piece ((t ^ 2) • q) 1 :=
          ⟨⟨h.1, s₁ • (1 : T.ChowRing)⟩, h.2, (T.piece 0).smul_mem s₁ SetLike.GradedOne.one_mem⟩
        (lefschetzBilin (QuadExt.piece T.piece ((t ^ 2) • q)) (T.dim + 1) degt wt.2 k hk).comp
          (ePiece ((t ^ 2) • q)).toLinearMap (ePiece ((t ^ 2) • q)).toLinearMap
      have hcont : ∀ x y : QuadExt.piece T.piece q k,
          ContinuousOn (fun t ↦ Bt t x y) (Set.Icc 0 1) := fun x y ↦ by
        have hEq : (fun t : ℝ ↦ Bt t x y) = fun t ↦
            φ (((⟨h.1, s₁ • (1 : T.ChowRing)⟩ : QuadExt T.ChowRing ((t ^ 2) • q)) ^
              (T.dim + 1 - 2 * k) * (⟨x.1.fst, x.1.snd⟩ * ⟨y.1.fst, y.1.snd⟩)).snd) := by
          ext t
          exact (hφ_eq _).symm
        rw [hEq]
        obtain ⟨hP1, hP2⟩ :=
          isPolyCurve_quadExt_pow q h.1 (s₁ • (1 : T.ChowRing)) (T.dim + 1 - 2 * k)
        have hprod_snd : IsPolyCurve (fun t : ℝ ↦
            (((⟨h.1, s₁ • (1 : T.ChowRing)⟩ : QuadExt T.ChowRing ((t ^ 2) • q)) ^
              (T.dim + 1 - 2 * k)) * (⟨x.1.fst, x.1.snd⟩ * ⟨y.1.fst, y.1.snd⟩)).snd) := by
          have h1 : (fun t : ℝ ↦ (((⟨h.1, s₁ • (1 : T.ChowRing)⟩ :
              QuadExt T.ChowRing ((t ^ 2) • q)) ^ (T.dim + 1 - 2 * k)) *
              (⟨x.1.fst, x.1.snd⟩ * ⟨y.1.fst, y.1.snd⟩)).snd) =
              fun t ↦ (((⟨h.1, s₁ • (1 : T.ChowRing)⟩ : QuadExt T.ChowRing ((t ^ 2) • q)) ^
                (T.dim + 1 - 2 * k)).fst * (x.1.fst * y.1.snd + x.1.snd * y.1.fst)) +
                (((⟨h.1, s₁ • (1 : T.ChowRing)⟩ : QuadExt T.ChowRing ((t ^ 2) • q)) ^
                  (T.dim + 1 - 2 * k)).snd * (x.1.fst * y.1.fst) +
                  (t ^ 2) • (((⟨h.1, s₁ • (1 : T.ChowRing)⟩ : QuadExt T.ChowRing ((t ^ 2) • q)) ^
                    (T.dim + 1 - 2 * k)).snd * (q * (x.1.snd * y.1.snd)))) := by
            ext t
            change _ * (x.1.fst * y.1.snd + x.1.snd * y.1.fst) +
                _ * (x.1.fst * y.1.fst + ((t ^ 2) • q) * (x.1.snd * y.1.snd)) = _
            rw [smul_mul_assoc, mul_add _ (x.1.fst * y.1.fst), mul_smul_comm]
          rw [h1]
          exact isPolyCurve_add (isPolyCurve_mul_const hP1 _)
            (isPolyCurve_add (isPolyCurve_mul_const hP2 _)
              (isPolyCurve_sq_smul (isPolyCurve_mul_const hP2 _)))
        exact (continuous_linearMap_isPolyCurve φ hprod_snd).continuousOn
      have hnd : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Bt t).toQuadraticMap.Nondegenerate := fun t ht ↦ by
        let _ : SetLike.GradedMonoid (QuadExt.piece T.piece ((t ^ 2) • q)) :=
          QuadExt.piece_gradedMonoid ((T.piece 2).smul_mem (t ^ 2) hq_mem)
        let degt : QuadExt.piece T.piece ((t ^ 2) • q) (T.dim + 1) →ₗ[ℝ] ℝ :=
          { toFun := fun x ↦ T.balancedDeg hT ⟨x.1.snd, x.2.2⟩
            map_add' := fun x y ↦ by rw [← map_add]; rfl
            map_smul' := fun r x ↦ by rw [RingHom.id_apply, ← map_smul]; rfl }
        let wt : QuadExt.piece T.piece ((t ^ 2) • q) 1 :=
          ⟨⟨h.1, s₁ • (1 : T.ChowRing)⟩, h.2, (T.piece 0).smul_mem s₁ SetLike.GradedOne.one_mem⟩
        have hPDt : SatisfiesPoincareDuality (QuadExt.piece T.piece ((t ^ 2) • q)) (T.dim + 1)
            degt :=
          satisfiesPoincareDuality_quadExt T.piece (T.piece_eq_bot_of_gt (Nat.lt_succ_self T.dim))
            hT_FK.poincare ((T.piece 2).smul_mem (t ^ 2) hq_mem)
        have hHLt : SatisfiesHardLefschetz (QuadExt.piece T.piece ((t ^ 2) • q)) (T.dim + 1)
            wt.2 := by
          by_cases ht0 : t = 0
          · subst ht0
            have h0 : (0 : T.ChowRing) = ((0 : ℝ) ^ 2) • q := by simp
            exact satisfiesHardLefschetz_of_algEquiv (quadCast h0) (hquadCast_mem h0)
              (QuadExt.ext rfl rfl) hKP0.2.1
          · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
            have hts_pos : 0 < t * s₁ := mul_pos ht_pos hs₁_pos
            have hts_lt : t * s₁ < s₀ := by
              have h1 : t * s₁ ≤ 1 * s₁ := mul_le_mul_of_nonneg_right ht.2 hs₁_pos.le
              have hs1_eq : s₁ = s₀ / 2 := rfl
              linarith
            let ℓt : E.piece 1 := ⟨p1BundleBaseHom T c h.1 + (t * s₁) • p1BundleZ T c,
              (E.piece 1).add_mem (p1BundleBaseHom_mem_piece T c h.2)
                ((E.piece 1).smul_mem (t * s₁) (p1BundleZ_mem_one T c))⟩
            have hHL_Et : SatisfiesHardLefschetz E.piece E.dim ℓt.2 :=
              satisfiesHardLefschetz_of_pd_starFullKahler hE hPD_E hstarE
                (hs₀_amp (t * s₁) hts_pos hts_lt)
            let eqv : E.ChowRing ≃ₐ[ℝ] QuadExt T.ChowRing ((t ^ 2) • q) :=
              (p1BundleAlgEquiv T c).trans (QuadExt.scaleEquiv q t ht0).symm
            have hmem_t : ∀ j x, eqv x ∈ QuadExt.piece T.piece ((t ^ 2) • q) j ↔ x ∈ E.piece j :=
              fun j x ↦ by
                rw [p1BundleAlgEquiv_mem_piece T c]
                have hsc := QuadExt.scaleEquiv_mem_piece (𝒜 := T.piece) (q := q) t ht0
                  (x := (QuadExt.scaleEquiv q t ht0).symm (p1BundleAlgEquiv T c x)) (k := j)
                rw [(QuadExt.scaleEquiv q t ht0).apply_symm_apply] at hsc
                exact hsc.symm
            have hℓ_img : eqv ℓt.1 = wt.1 := by
              apply (QuadExt.scaleEquiv q t ht0).injective
              simp only [eqv, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
              change p1BundleAlgEquiv T c (p1BundleBaseHom T c h.1 + (t * s₁) • p1BundleZ T c) = _
              rw [map_add, map_smul, p1BundleAlgEquiv_baseHom, p1BundleAlgEquiv_p1BundleZ]
              apply QuadExt.ext
              · simp [wt]
              · simp [wt, smul_smul]
            exact satisfiesHardLefschetz_of_algEquiv eqv hmem_t hℓ_img hHL_Et
        have hnd_orig := nondegenerate_lefschetzBilin_of_pd_hl
          (QuadExt.piece T.piece ((t ^ 2) • q)) (T.dim + 1) hPDt hHLt k hk
        let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
        rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, Submodule.eq_bot_iff] at hnd_orig ⊢
        intro x hx
        have hx' : ePiece ((t ^ 2) • q) x = 0 := by
          refine hnd_orig (ePiece ((t ^ 2) • q) x) (QuadraticMap.mem_radical_iff'.mpr ⟨?_, ?_⟩)
          · exact (QuadraticMap.mem_radical_iff'.mp hx).1
          · intro y
            have hy := (QuadraticMap.mem_radical_iff'.mp hx).2 ((ePiece ((t ^ 2) • q)).symm y)
            change lefschetzBilin (QuadExt.piece T.piece ((t ^ 2) • q)) (T.dim + 1) degt wt.2 k hk
                (ePiece ((t ^ 2) • q) (x + (ePiece ((t ^ 2) • q)).symm y))
                (ePiece ((t ^ 2) • q) (x + (ePiece ((t ^ 2) • q)).symm y)) =
              lefschetzBilin (QuadExt.piece T.piece ((t ^ 2) • q)) (T.dim + 1) degt wt.2 k hk
                (ePiece ((t ^ 2) • q) ((ePiece ((t ^ 2) • q)).symm y))
                (ePiece ((t ^ 2) • q) ((ePiece ((t ^ 2) • q)).symm y)) at hy
            rw [map_add, LinearEquiv.apply_symm_apply] at hy
            exact hy
        exact (ePiece ((t ^ 2) • q)).injective (by simpa using hx')
      have hconst := sigPos_const_of_nondegenerate_Icc Bt hcont hnd 1 ⟨zero_le_one, le_rfl⟩
        0 ⟨le_rfl, zero_le_one⟩
      have hB1 : Bt 1 = lefschetzBilin (QuadExt.piece T.piece q) (T.dim + 1) degQ w1.2 k hk := by
        ext x y
        change T.balancedDeg hT _ = T.balancedDeg hT _
        congr 1; apply Subtype.ext
        exact hquad_snd_eq (by simp : ((1 : ℝ) ^ 2) • q = q)
          (h.1, s₁ • 1) (x.1.fst, x.1.snd) (y.1.fst, y.1.snd) (T.dim + 1 - 2 * k)
      have heqv0 : QuadraticMap.Equivalent (Bt 0).toQuadraticMap
          (lefschetzBilin (QuadExt.piece T.piece (0 : T.ChowRing)) (T.dim + 1) deg0
            w0.2 k hk).toQuadraticMap := by
        refine ⟨ePiece (0 : T.ChowRing), fun x ↦ ?_⟩
        change T.balancedDeg hT _ = T.balancedDeg hT _
        congr 1; apply Subtype.ext
        exact (hquad_snd_eq (by simp : ((0 : ℝ) ^ 2) • q = 0)
          (h.1, s₁ • 1) (x.1.fst, x.1.snd) (x.1.fst, x.1.snd) (T.dim + 1 - 2 * k)).symm
      rw [hB1] at hconst
      exact ⟨hconst.1.trans heqv0.sigPos_eq, hconst.2.trans heqv0.sigNeg_eq⟩
    have hHR_Q1 : SatisfiesHodgeRiemann (QuadExt.piece T.piece q) (T.dim + 1) degQ w1.2 :=
      satisfiesHodgeRiemann_of_sig_eq (QuadExt.piece T.piece (0 : T.ChowRing))
        (QuadExt.piece T.piece q) hvan0 hvanQ hKP0 hPD_Q hHL_Q1 hsig
    have hKP_Q1 : SatisfiesKahlerPackage (QuadExt.piece T.piece q) (T.dim + 1) degQ w1.2 :=
      ⟨hPD_Q, hHL_Q1, hHR_Q1⟩
    have hKP_E1 : SatisfiesKahlerPackage E.piece E.dim (E.balancedDeg hE) ℓ₁.2 := by
      have hdeg_eq : ∀ x : QuadExt.piece T.piece q (T.dim + 1),
          E.balancedDeg hE ⟨(p1BundleAlgEquiv T c).symm x.1,
            (p1BundleAlgEquiv_mem_piece T c).mpr
              (by rw [(p1BundleAlgEquiv T c).apply_symm_apply]; exact x.2)⟩ = degQ x := fun x ↦ by
        rw [balancedDeg_p1Bundle T c hT]
        change T.balancedDeg hT _ = T.balancedDeg hT _
        congr 1; apply Subtype.ext
        change ((p1BundleAlgEquiv T c) ((p1BundleAlgEquiv T c).symm x.1)).snd = x.1.snd
        rw [(p1BundleAlgEquiv T c).apply_symm_apply]
      have hmem_symm : ∀ k x, (p1BundleAlgEquiv T c).symm x ∈ E.piece k ↔
          x ∈ QuadExt.piece T.piece q k := fun k x ↦ by
        rw [p1BundleAlgEquiv_mem_piece, (p1BundleAlgEquiv T c).apply_symm_apply]
      have hℓ_symm : (p1BundleAlgEquiv T c).symm w1.1 = ℓ₁.1 := by
        rw [← hℓ₁_img, (p1BundleAlgEquiv T c).symm_apply_apply]
      exact satisfiesKahlerPackage_of_algEquiv (p1BundleAlgEquiv T c).symm hmem_symm hdeg_eq
        hℓ_symm hKP_Q1
    exact fullKahler_of_star_one_nef hE hstarE ⟨ℓ₁, hℓ₁_amp⟩ hℓ₁_amp.isNef hKP_E1

/-- **2-Cone Subdivision Closure**: if `S` satisfies `FullKahler`, then `S.subdiv u v` satisfies
`FullKahler` for every 2-cone `{u, v} ∈ S.cones`. -/
theorem FullKahler.subdiv {V : Type} [Fintype V] [DecidableEq V]
    {S : SimplicialFan V} {hbal : S.IsBalanced} (hFK : S.FullKahler hbal)
    (u v : V) (huv_ne : u ≠ v) (huv_cone : ({u, v} : Finset V) ∈ S.cones) :
    (S.subdiv u v huv_ne huv_cone).FullKahler (hbal.subdiv u v huv_ne huv_cone) := by
  suffices haux : ∀ n {W : Type} [Fintype W] [DecidableEq W]
      {T : SimplicialFan W} {hT : T.IsBalanced},
      T.dim = n → T.FullKahler hT → ∀ (a b : W) (hab_ne : a ≠ b)
        (hab_cone : ({a, b} : Finset W) ∈ T.cones),
        (T.subdiv a b hab_ne hab_cone).FullKahler (hT.subdiv a b hab_ne hab_cone) from
    haux S.dim rfl hFK u v huv_ne huv_cone
  intro n
  induction n with
  | zero =>
    intro W _ _ T _ hd _ a b hab_ne hab_cone
    have h2 := T.subdiv_two_le_dim a b hab_ne hab_cone
    omega
  | succ m ih =>
    intro W _ _ T hT hd hT_FK a b hab_ne hab_cone
    let T' := T.subdiv a b hab_ne hab_cone
    let hT' : T'.IsBalanced := hT.subdiv a b hab_ne hab_cone
    let B := T.subdivBase a b hab_ne hab_cone
    let hB : B.IsBalanced := (hT.star b).star (T.subdivUStarVert a b hab_ne hab_cone)
    have hB_FK : B.FullKahler hB := (hT_FK.star b).star (T.subdivUStarVert a b hab_ne hab_cone)
    -- (1) All stars of `T'` satisfy `FullKahler`.
    have hstarT' : ∀ x : Option W, (T'.star x).FullKahler (hT'.star x) := fun x ↦ by
      cases x with
      | none =>
        obtain ⟨c, ⟨e⟩⟩ := T.exists_subdivStarNoneIso a b hab_ne hab_cone
        exact (hB_FK.p1Bundle c).fanIso e.symm
      | some w =>
        by_cases hwa : w = a
        · subst hwa
          exact (hT_FK.star w).fanIso (T.subdivStarSomeUIso w b hab_ne hab_cone).symm
        · by_cases hwb : w = b
          · subst hwb
            exact (hT_FK.star w).fanIso (T.subdivStarSomeVIso a w hab_ne hab_cone).symm
          · by_cases h3 : ({a, b, w} : Finset W) ∈ T.cones
            · have e := T.subdivStarSomeSubdivIso a b hab_ne hab_cone w hwa hwb h3
              have hwa_cone : ({w, a} : Finset W) ∈ T.cones := T.down_closed h3 fun z hz ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
              have hwb_cone : ({w, b} : Finset W) ∈ T.cones := T.down_closed h3 fun z hz ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto
              let aw : T.StarVert w := ⟨a, Ne.symm hwa, hwa_cone⟩
              let bw : T.StarVert w := ⟨b, Ne.symm hwb, hwb_cone⟩
              have habw_ne : aw ≠ bw := fun h ↦ hab_ne (congrArg Subtype.val h)
              have habw_cone : ({aw, bw} : Finset (T.StarVert w)) ∈ (T.star w).cones := by
                rw [mem_star_cones_iff, T.insert_starLift_pair w aw bw]
                dsimp only [aw, bw]
                rw [Finset.pair_comm w b]
                exact h3
              have hrec := ih (show (T.star w).dim = m by simp [hd]) (hT_FK.star w)
                aw bw habw_ne habw_cone
              exact hrec.fanIso e.symm
            · exact (hT_FK.star w).fanIso
                (T.subdivStarSomeOtherIso a b hab_ne hab_cone w hwa hwb h3).symm
    -- (2) Pullback of an ample class `h` on `T` satisfies `KP` on `T'` via `orthoDecomp`.
    obtain ⟨h, hh⟩ := hT_FK.exists_isAmple
    let ℓ₀ : T'.piece 1 := T.subdivPullPiece a b hab_ne hab_cone 1 h
    have hℓ₀_nef : T'.IsNef ℓ₀ := hh.isNef.subdivPull a b hab_ne hab_cone
    let hB_cls : B.piece 1 :=
      (T.star b).starPullPiece (T.subdivUStarVert a b hab_ne hab_cone) 1 (T.starPullPiece b 1 h)
    have hhB : B.IsAmple hB_cls := (hh.starPull b).starPull (T.subdivUStarVert a b hab_ne hab_cone)
    have hKP₀ : SatisfiesKahlerPackage T'.piece T'.dim (T'.balancedDeg hT') ℓ₀.2 := by
      refine satisfiesKahlerPackage_of_orthoDecomp T'.piece T.piece
        (d := T.dim) (deg := T'.balancedDeg hT') (deg₀ := T.balancedDeg hT)
        (ℓ := ℓ₀.1) (hℓ := ℓ₀.2) (ℓ₀ := h.1) (hℓ₀ := h.2)
        (ι := Unit) (B := fun _ ↦ B.ChowRing) (ℬ := fun _ ↦ B.piece)
        (dB := fun _ ↦ B.dim)
        (hdB := fun _ ↦ by
          have := T.subdiv_two_le_dim a b hab_ne hab_cone
          rw [subdivBase_dim]; omega)
        (degB := fun _ ↦ B.balancedDeg hB)
        (ℓB := fun _ ↦ hB_cls.1) (hℓB := fun _ ↦ hB_cls.2)
        (hvan₀ := T.piece_eq_bot_of_gt (Nat.lt_succ_self T.dim))
        (hvanB := fun _ ↦ B.piece_eq_bot_of_gt (Nat.lt_succ_self B.dim))
        (θ := (T.subdivPull a b hab_ne hab_cone).toLinearMap)
        (hθ_mem := fun hx ↦ T.subdivPull_mem_piece a b hab_ne hab_cone hx)
        (ψ := fun _ ↦ T.subdivPush a b hab_ne hab_cone)
        (hψ_mem := fun _ {_ _} hy ↦ T.subdivPush_mem_piece a b hab_ne hab_cone hy)
        (hspan0 := fun z hz ↦ by
          rw [T'.piece_zero_eq_span_one, Submodule.mem_span_singleton] at hz
          obtain ⟨r, rfl⟩ := hz
          refine ⟨r • (1 : T.ChowRing), (T.piece 0).smul_mem r SetLike.GradedOne.one_mem, ?_⟩
          change r • (1 : T'.ChowRing) = T.subdivPull a b hab_ne hab_cone (r • 1)
          rw [map_smul, map_one])
        (hspanS := fun k z hz ↦ by
          obtain ⟨x, hx, y, hy, hEq⟩ := T.subdiv_piece_decomp a b hab_ne hab_cone hz
          exact ⟨x, hx, fun _ ↦ ⟨y, hy⟩, by simpa using hEq⟩)
        (hθ_mul := fun x ↦ (map_mul (T.subdivPull a b hab_ne hab_cone) h.1 x).symm)
        (hψ_mul := fun _ y ↦ T.subdivPull_mul_subdivPush a b hab_ne hab_cone h.1 y)
        (hdeg_θ := fun {_ _} hm {_ _} hx₁ hx₂ ↦ by
          have h1 := T.balancedDeg_subdivPull hT a b hab_ne hab_cone
            ⟨_ * _, hm ▸ SetLike.GradedMul.mul_mem hx₁ hx₂⟩
          rw [← h1]
          congr 1; apply Subtype.ext
          change T.subdivPull a b hab_ne hab_cone _ * T.subdivPull a b hab_ne hab_cone _ =
            T.subdivPull a b hab_ne hab_cone (_ * _)
          exact (map_mul _ _ _).symm)
        (hdeg_cross := fun _ {_ _} hm {_} hx {_} hy ↦ by
          have h0 := T.subdivPull_mul_subdivPush_eq_zero a b hab_ne hab_cone hx hy hm
          trans (T'.balancedDeg hT') 0
          · congr 1; exact Subtype.ext h0
          · exact map_zero _)
        (hdeg_off := fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
        (hdeg_diag := fun _ {_ _} hm {_} hy₁ {_} hy₂ ↦
          T.balancedDeg_subdivPush_mul hT a b hab_ne hab_cone hy₁ hy₂ hm)
        (hT_FK.kahler hh) (fun _ ↦ hB_FK.kahler hhB)
    -- (3) Existence of an ample class on `T'` and Ample-Cone Propagation!
    obtain ⟨ε₀, hε₀_pos, hε₀_amp⟩ := hh.subdivPull_sub_eps a b hab_ne hab_cone
    exact fullKahler_of_star_one_nef hT' hstarT'
      ⟨_, hε₀_amp (ε₀ / 2) (half_pos hε₀_pos) (half_lt_self hε₀_pos)⟩ hℓ₀_nef hKP₀

end BlowupClosure

end SimplicialFan

