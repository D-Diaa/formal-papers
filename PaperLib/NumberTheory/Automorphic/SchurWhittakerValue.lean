/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
public import PaperLib.NumberTheory.Automorphic.SchurWhittakerValue.DominantCoweightSchur
public import PaperLib.NumberTheory.Automorphic.SchurWhittakerValue.DemazureLusztigOperator
public import PaperLib.NumberTheory.Automorphic.SchurWhittakerValue.UnipotentConductorVanishing
public import PaperLib.NumberTheory.Automorphic.SchurWhittakerValue.WeylBialternantSum
public import PaperLib.NumberTheory.Automorphic.SchurWhittakerValue.IwahoriWhittakerRecurrence
public import PaperLib.NumberTheory.Automorphic.SchurWhittakerValue.ExplicitRankSpecializations
/-!
# The Casselman–Shalika Unramified Whittaker Formula on $\mathrm{GL}_n$

This module develops the group-level theory of unramified spherical Whittaker functions on
$\mathrm{GL}_n(F)$: general-rank non-archimedean Iwasawa factorization
(`isIwasawaField_of_isUniformizerValuedField`), Tate's $p$-adic additive characters
(`pAdicRatAddChar`), group-level spherical Whittaker models (`SphericalWhittakerVector` /
`SphericalWhittakerModel`, `canonicalWhittaker`), the Casselman–Shalika formula and uniqueness
(`casselmanShalika_formula`, `casselmanShalika_iwasawa_formula`, `sphericalWhittakerModel_unique`),
the five-way equivalence (`casselmanShalika_fiveWay_equivalence`), Demazure–Lusztig
eigenrelations, symmetries, low-rank evaluations, Ramanujan–Deligne / Luo–Rudnick–Sarnak bounds,
$p$-adic specializations, and sharpness counterexamples (Shintani 1976; Casselman–Shalika 1980;
Bump 1997, §§4.6–4.7).
-/
public section
namespace PaperLib.Automorphic.SchurWhittakerValue
open Finset Matrix MvPolynomial UnipotentConductorVanishing
/-! ### 1. General-Rank Non-Archimedean Iwasawa Factorization and Tate's $p$-Adic Characters -/
section GeneralIwasawa
/-- Off-diagonal elementary transvection $I_n + x E_{p, q} \in \mathrm{GL}_n(\mathcal{O})$. -/
@[expose] def integralTransvection {n : ℕ} {F : Type*} [CommRing F] {𝒪 : Subring F} {p q : Fin n}
    (hpq : p ≠ q) {x : F} (hx : x ∈ 𝒪) : integralGL n 𝒪 := by
  let g : GL (Fin n) F :=
    { val := 1 + Matrix.single p q x
      inv := 1 + Matrix.single p q (-x)
      val_inv := by
        rw [one_add_single_mul_one_add_single hpq, add_neg_cancel, Matrix.single_zero, add_zero]
      inv_val := by
        rw [one_add_single_mul_one_add_single hpq, neg_add_cancel, Matrix.single_zero, add_zero] }
  have hent : ∀ (y : F), y ∈ 𝒪 → ∀ i j : Fin n, (1 + Matrix.single p q y) i j ∈ 𝒪 := by
    intro y hy i j
    rw [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    refine 𝒪.add_mem ?_ ?_
    · split_ifs
      · exact 𝒪.one_mem
      · exact 𝒪.zero_mem
    · split_ifs
      · exact hy
      · exact 𝒪.zero_mem
  exact ⟨g, ⟨hent x hx, hent (-x) (𝒪.neg_mem hx)⟩⟩

private lemma mul_integralTransvection_apply {n : ℕ} {F : Type*} [CommRing F] {𝒪 : Subring F}
    {p q : Fin n} (hpq : p ≠ q) {x : F} (hx : x ∈ 𝒪) (M : GL (Fin n) F) (i j : Fin n) :
    (M * (integralTransvection hpq hx).1).1 i j = M.1 i j + if j = q then M.1 i p * x else 0 := by
  let A : Matrix (Fin n) (Fin n) F := M.1
  change (A * (1 + Matrix.single p q x)) i j = A i j + if j = q then A i p * x else 0
  rw [mul_add, mul_one, Matrix.add_apply, Matrix.mul_apply, Finset.sum_eq_single p]
  · by_cases hjq : j = q
    · subst hjq
      simp
    · rw [ite_eq_right hjq, add_zero, Matrix.single_apply,
        ite_eq_right (fun h ↦ hjq h.2.symm), mul_zero, add_zero]
  · intro b _ hbp
    rw [Matrix.single_apply, ite_eq_right (fun h ↦ hbp h.1.symm), mul_zero]
  · exact fun hp ↦ False.elim (hp (Finset.mem_univ p))
variable {n : ℕ} {F : Type*} [Field F] {𝒪 : Subring F} {ϖ : F}
private lemma exists_transvection_kill_entry (hval : IsUniformizerValuedField 𝒪 ϖ)
    (M : GL (Fin n) F) {c r : Fin n} (hcr : c < r) : ∃ k : integralGL n 𝒪, (M * k.1).1 r c = 0 ∧
      (∀ i j : Fin n, r < i → M.1 i c = 0 → M.1 i r = 0 → M.1 i j = 0 → (M * k.1).1 i j = 0) ∧
      (∀ j : Fin n, j.1 < c.1 → M.1 r j = 0 → (M * k.1).1 r j = 0) := by
  have hne : c ≠ r := ne_of_lt hcr
  have hpres_one : ∀ {p q : Fin n} (hpq : p ≠ q) {z : F} (hz : z ∈ 𝒪),
      (p = c ∨ p = r) → c ≤ q → ∀ (N : GL (Fin n) F),
      (∀ i j : Fin n, r < i → N.1 i c = 0 → N.1 i r = 0 → N.1 i j = 0 →
        (N * (integralTransvection hpq hz).1).1 i j = 0) ∧
      (∀ j : Fin n, j.1 < c.1 → N.1 r j = 0 →
        (N * (integralTransvection hpq hz).1).1 r j = 0) := by
    intro p q hpq z hz hp hq N
    refine ⟨fun i j _ hNic hNir hNij ↦ ?_, fun j hjc hNrj ↦ ?_⟩
    · rw [mul_integralTransvection_apply, hNij, zero_add]
      rcases hp with rfl | rfl
      · simp [hNic]
      · simp [hNir]
    · rw [mul_integralTransvection_apply, hNrj, zero_add]
      exact ite_eq_right (Fin.ne_of_val_ne (Nat.ne_of_lt (lt_of_lt_of_le hjc hq)))
  have hpres_two : ∀ {z : F} (hz : z ∈ 𝒪),
      let t₁ := integralTransvection hne hz
      let t₂ := integralTransvection hne.symm (𝒪.neg_mem 𝒪.one_mem)
      (∀ i j : Fin n, r < i → M.1 i c = 0 → M.1 i r = 0 → M.1 i j = 0 →
        (M * (t₁ * t₂).1).1 i j = 0) ∧
      (∀ j : Fin n, j.1 < c.1 → M.1 r j = 0 → (M * (t₁ * t₂).1).1 r j = 0) := by
    intro z hz
    dsimp only
    let t₁ := integralTransvection hne hz
    have hp₁ := hpres_one hne hz (Or.inl rfl) (le_of_lt hcr) M
    have hp₂ := hpres_one hne.symm (𝒪.neg_mem 𝒪.one_mem) (Or.inr rfl) le_rfl (M * t₁.1)
    refine ⟨fun i j hri hMic hMir hMij ↦ ?_, fun j hjc hMrj ↦ ?_⟩
    · rw [Subgroup.coe_mul, ← mul_assoc]
      exact hp₂.1 i j hri (hp₁.1 i c hri hMic hMir hMic) (hp₁.1 i r hri hMic hMir hMir)
        (hp₁.1 i j hri hMic hMir hMij)
    · rw [Subgroup.coe_mul, ← mul_assoc]
      exact hp₂.2 j hjc (hp₁.2 j hjc hMrj)
  by_cases hx : M.1 r c = 0
  · exact ⟨1, by simpa using hx, fun _ _ _ _ _ h ↦ by simpa using h, fun _ _ h ↦ by simpa using h⟩
  · by_cases hy : M.1 r r = 0
    · refine ⟨integralTransvection hne 𝒪.one_mem *
        integralTransvection hne.symm (𝒪.neg_mem 𝒪.one_mem), ?_,
        (hpres_two 𝒪.one_mem).1, (hpres_two 𝒪.one_mem).2⟩
      rw [Subgroup.coe_mul, ← mul_assoc, mul_integralTransvection_apply, ite_eq_left rfl,
        mul_integralTransvection_apply, ite_eq_right hne, mul_integralTransvection_apply,
        ite_eq_left rfl, hy]
      ring
    · obtain ⟨_, mx, hmx⟩ := hval.2.2 (M.1 r c) hx
      obtain ⟨_, my, hmy⟩ := hval.2.2 (M.1 r r) hy
      by_cases hle : my ≤ mx
      · have hq : -(M.1 r c / M.1 r r) ∈ 𝒪 :=
          𝒪.neg_mem (div_mem_subring_of_uniformizer_pow hval.1 hval.2.1 hmx hmy hle)
        refine ⟨integralTransvection hne.symm hq, ?_,
          (hpres_one hne.symm hq (Or.inr rfl) le_rfl M).1,
          (hpres_one hne.symm hq (Or.inr rfl) le_rfl M).2⟩
        rw [mul_integralTransvection_apply, ite_eq_left rfl]
        linear_combination -(mul_div_cancel₀ (M.1 r c) hy)
      · have hq : 1 - M.1 r r / M.1 r c ∈ 𝒪 := 𝒪.sub_mem 𝒪.one_mem
          (div_mem_subring_of_uniformizer_pow hval.1 hval.2.1 hmy hmx (by omega))
        refine ⟨integralTransvection hne hq *
          integralTransvection hne.symm (𝒪.neg_mem 𝒪.one_mem), ?_,
          (hpres_two hq).1, (hpres_two hq).2⟩
        rw [Subgroup.coe_mul, ← mul_assoc, mul_integralTransvection_apply, ite_eq_left rfl,
          mul_integralTransvection_apply, ite_eq_right hne, mul_integralTransvection_apply,
          ite_eq_left rfl]
        linear_combination mul_div_cancel₀ (M.1 r r) hx

private lemma clear_row_prefix (hval : IsUniformizerValuedField 𝒪 ϖ) (r : Fin n) :
    ∀ s : ℕ, s ≤ r.1 → ∀ M : GL (Fin n) F, (∀ i j : Fin n, r < i → j < i → M.1 i j = 0) →
      ∃ k : integralGL n 𝒪, (∀ i j : Fin n, r < i → j < i → (M * k.1).1 i j = 0) ∧
        (∀ j : Fin n, j.1 < s → (M * k.1).1 r j = 0) := by
  intro s
  induction s with
  | zero =>
    exact fun _ _ hlow ↦ ⟨1, by simpa using hlow, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩
  | succ s ih =>
    intro hsr M hlow
    obtain ⟨k₀, hlow₀, hpre₀⟩ := ih (Nat.le_of_succ_le hsr) M hlow
    let c : Fin n := ⟨s, lt_of_lt_of_le hsr (le_of_lt r.isLt)⟩
    have hcr : c < r := hsr
    obtain ⟨k₁, hrc, hp_low, hp_pre⟩ := exists_transvection_kill_entry hval (M * k₀.1) hcr
    refine ⟨k₀ * k₁, fun i j hri hji ↦ ?_, fun j hjs ↦ ?_⟩
    · rw [Subgroup.coe_mul, ← mul_assoc]
      exact hp_low i j hri (hlow₀ i c hri (lt_trans hcr hri))
        (hlow₀ i r hri hri) (hlow₀ i j hri hji)
    · rw [Subgroup.coe_mul, ← mul_assoc]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjs with hlt | heq
      · exact hp_pre j hlt (hpre₀ j hlt)
      · rwa [show j = c from Fin.ext heq]

theorem exists_mul_integralGL_upperTriangular (hval : IsUniformizerValuedField 𝒪 ϖ)
    (g : GL (Fin n) F) : ∃ k : integralGL n 𝒪, ∀ i j : Fin n, j < i → (g * k.1).1 i j = 0 := by
  suffices hstep : ∀ m : ℕ, m ≤ n → ∀ M : GL (Fin n) F,
      ∃ k : integralGL n 𝒪, ∀ i j : Fin n, n - m ≤ i.1 → j < i → (M * k.1).1 i j = 0 by
    obtain ⟨k, hk⟩ := hstep n le_rfl g
    exact ⟨k, fun i j hji ↦ hk i j (by omega) hji⟩
  intro m
  induction m with
  | zero => exact fun _ _ ↦ ⟨1, fun i _ hi _ ↦ absurd hi (not_le_of_gt i.isLt)⟩
  | succ m ih =>
    intro hmn M
    obtain ⟨k₀, hk₀⟩ := ih (Nat.le_of_succ_le hmn) M
    let r : Fin n := ⟨n - (m + 1), by omega⟩
    have hlow : ∀ i j : Fin n, r < i → j < i → (M * k₀.1).1 i j = 0 := by
      intro i j hri hji
      change n - (m + 1) < i.1 at hri
      exact hk₀ i j (by omega) hji
    obtain ⟨k₁, hlow₁, hrow₁⟩ := clear_row_prefix hval r r.1 le_rfl (M * k₀.1) hlow
    refine ⟨k₀ * k₁, fun i j hi hji ↦ ?_⟩
    rw [Subgroup.coe_mul, ← mul_assoc]
    rcases lt_or_eq_of_le (show r.1 ≤ i.1 from hi) with hgt | heq
    · exact hlow₁ i j hgt hji
    · have hir : i = r := Fin.ext heq.symm
      subst hir
      exact hrow₁ j hji

theorem upperTriangular_mem_iwasawaSubset (hval : IsUniformizerValuedField 𝒪 ϖ)
    (B : GL (Fin n) F) (hB : ∀ i j : Fin n, j < i → B.1 i j = 0) :
    B ∈ iwasawaSubset 𝒪 ϖ hval.2.1 := by
  classical
  have hprod_ne : (∏ i : Fin n, B.1 i i) ≠ 0 := by
    rw [← Matrix.det_of_isUpperTriangular (fun i j hij ↦ hB i j hij)]
    exact Matrix.GeneralLinearGroup.det_ne_zero B
  have hdiag_ne : ∀ i : Fin n, B.1 i i ≠ 0 :=
    fun i ↦ (Finset.prod_ne_zero_iff.mp hprod_ne) i (Finset.mem_univ i)
  let hfac := fun i : Fin n ↦ hval.2.2 (B.1 i i) (hdiag_ne i)
  let d : Fin n → 𝒪ˣ := fun i ↦ (hfac i).choose
  let lam : Fin n → ℤ := fun i ↦ (hfac i).choose_spec.choose
  have hd_spec : ∀ i : Fin n, B.1 i i = ((d i).1 : F) * ϖ ^ lam i :=
    fun i ↦ (hfac i).choose_spec.choose_spec
  let k : integralGL n 𝒪 := ⟨diagUnitsGL d, diagUnitsGL_mem_integralGL d⟩
  let a : GL (Fin n) F := diagCoweight ϖ hval.2.1 lam
  let u_gl : GL (Fin n) F := B * k.1⁻¹ * a⁻¹
  have hu_mem : u_gl ∈ upperUnipotent n F := by
    rw [mem_upperUnipotent_iff]
    have hu_val : u_gl.1 = B.1 * Matrix.diagonal (fun i ↦ (((d i)⁻¹).1 : F)) *
        Matrix.diagonal (fun i ↦ ϖ ^ (-lam i)) := rfl
    refine ⟨fun i ↦ ?_, fun i j hji ↦ ?_⟩
    · rw [hu_val, Matrix.mul_diagonal, Matrix.mul_diagonal, hd_spec i]
      have hd_inv : ((d i).1 : F) * (((d i)⁻¹).1 : F) = 1 :=
        congrArg Subtype.val (congrArg Units.val (mul_inv_cancel (d i)))
      have hϖ_inv : ϖ ^ lam i * ϖ ^ (-lam i) = 1 := by
        rw [← zpow_add₀ hval.2.1, add_neg_cancel, zpow_zero]
      linear_combination (ϖ ^ lam i * ϖ ^ (-lam i)) * hd_inv + hϖ_inv
    · rw [hu_val, Matrix.mul_diagonal, Matrix.mul_diagonal, hB i j hji, zero_mul, zero_mul]
  refine ⟨⟨u_gl, hu_mem⟩, lam, k, ?_⟩
  change B = (B * k.1⁻¹ * a⁻¹) * a * k.1
  group

/-- **General-Rank Non-Archimedean Iwasawa Decomposition** across all ranks `n ∈ ℕ`. -/
theorem isIwasawaField_of_isUniformizerValuedField (hval : IsUniformizerValuedField 𝒪 ϖ) :
    IsIwasawaField n 𝒪 ϖ hval.2.1 := by
  intro g
  obtain ⟨k₁, hk₁⟩ := exists_mul_integralGL_upperTriangular hval g
  obtain ⟨u, lam, k₂, hgk₁⟩ := upperTriangular_mem_iwasawaSubset hval (g * k₁.1) hk₁
  refine ⟨u, lam, k₂ * k₁⁻¹, ?_⟩
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  calc g = (g * k₁.1) * k₁.1⁻¹ := by group
    _ = (u.1 * diagCoweight ϖ hval.2.1 lam * k₂.1) * k₁.1⁻¹ := by rw [hgk₁]
    _ = u.1 * diagCoweight ϖ hval.2.1 lam * (k₂.1 * k₁.1⁻¹) := by group
end GeneralIwasawa
section PadicAddChar
theorem exists_pow_mul_not_dvd {p : ℕ} (hp : Nat.Prime p) :
    ∀ d : ℕ, 0 < d → ∃ k m : ℕ, p ^ k * m = d ∧ ¬ p ∣ m := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd
    by_cases hp_dvd : p ∣ d
    · obtain ⟨c, rfl⟩ := hp_dvd
      have hc_pos : 0 < c := Nat.pos_of_mul_pos_left hd
      obtain ⟨k, m, hkm, hndvd⟩ := ih c (lt_mul_of_one_lt_left hc_pos hp.one_lt) hc_pos
      exact ⟨k + 1, m, by rw [pow_succ', mul_assoc, hkm], hndvd⟩
    · exact ⟨0, d, one_mul d, hp_dvd⟩

private lemma den_dvd_of_natCast_mul_eq_intCast {d : ℕ} {r : ℚ} {z : ℤ}
    (h : (d : ℚ) * r = (z : ℚ)) : r.den ∣ d := by
  have hr : r * (r.den : ℚ) = (r.num : ℚ) := by
    have hd := div_mul_cancel₀ (r.num : ℚ) (Nat.cast_ne_zero.mpr r.den_nz : (r.den : ℚ) ≠ 0)
    rwa [Rat.num_div_den r] at hd
  have hq : (d : ℚ) * (r.num : ℚ) = (z : ℚ) * (r.den : ℚ) := by
    linear_combination (d : ℚ) * hr.symm + (r.den : ℚ) * h
  have hz : (d : ℤ) * r.num = z * (r.den : ℤ) := by exact_mod_cast hq
  have habs := congrArg Int.natAbs hz
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at habs
  exact r.reduced.symm.dvd_of_dvd_mul_right ⟨z.natAbs, by linear_combination habs⟩

/-- The $p$-adic principal part $\{q\}_p \in \mathbb{Z}[1/p] \subseteq \mathbb{Q}$. -/
@[expose] noncomputable def pPrincipalPart (p : ℕ) (hp : Nat.Prime p) (q : ℚ) : ℚ :=
  let h := exists_pow_mul_not_dvd hp q.den q.den_pos
  ((q.num * Int.gcdA (h.choose_spec.choose : ℤ) ((p ^ h.choose : ℕ) : ℤ) : ℤ) : ℚ) /
    ((p : ℚ) ^ h.choose)

private theorem pPrincipalPart_props (p : ℕ) (hp : Nat.Prime p) (q : ℚ) :
    (∃ k : ℕ, (p : ℚ) ^ k * pPrincipalPart p hp q ∈ intSubringRat) ∧
      q - pPrincipalPart p hp q ∈ pAdicLocalSubring p hp := by
  let h := exists_pow_mul_not_dvd hp q.den q.den_pos
  let k := h.choose
  let m := h.choose_spec.choose
  have hkm : p ^ k * m = q.den := h.choose_spec.choose_spec.1
  have hndvd : ¬ p ∣ m := h.choose_spec.choose_spec.2
  let u := Int.gcdA (m : ℤ) ((p ^ k : ℕ) : ℤ)
  let v := Int.gcdB (m : ℤ) ((p ^ k : ℕ) : ℤ)
  have hpk_ne : (p : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.ne_zero)
  have hp_mul : (p : ℚ) ^ k * pPrincipalPart p hp q = ((q.num * u : ℤ) : ℚ) := by
    change (p : ℚ) ^ k * (((q.num * u : ℤ) : ℚ) / ((p : ℚ) ^ k)) = _
    exact mul_div_cancel₀ _ hpk_ne
  refine ⟨⟨k, q.num * u, hp_mul.symm⟩, ?_⟩
  have hcop : Nat.Coprime m (p ^ k) := (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right k
  have hbez_z : (1 : ℤ) = (m : ℤ) * u + ((p ^ k : ℕ) : ℤ) * v := by
    have hg := Int.gcd_eq_gcd_ab (m : ℤ) ((p ^ k : ℕ) : ℤ)
    have hgcd1 : Int.gcd (m : ℤ) ((p ^ k : ℕ) : ℤ) = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact hcop
    rwa [hgcd1, Nat.cast_one] at hg
  have hbez_q : (1 : ℚ) = (m : ℚ) * (u : ℚ) + (p : ℚ) ^ k * (v : ℚ) := by exact_mod_cast hbez_z
  have hden_q : (q.den : ℚ) = (p : ℚ) ^ k * (m : ℚ) := by exact_mod_cast hkm.symm
  have hq_mul : q * (q.den : ℚ) = (q.num : ℚ) := by
    have hd := div_mul_cancel₀ (q.num : ℚ) (Nat.cast_ne_zero.mpr q.den_nz : (q.den : ℚ) ≠ 0)
    rwa [Rat.num_div_den q] at hd
  have hm_diff : (m : ℚ) * (q - pPrincipalPart p hp q) = ((q.num * v : ℤ) : ℚ) := by
    refine mul_left_cancel₀ hpk_ne ?_
    push_cast at hp_mul ⊢
    linear_combination q * hden_q.symm + hq_mul - (m : ℚ) * hp_mul + (q.num : ℚ) * hbez_q
  rw [mem_pAdicLocalSubring_iff]
  exact fun hdvd ↦ hndvd (dvd_trans hdvd (den_dvd_of_natCast_mul_eq_intCast hm_diff))

private theorem mem_intSubringRat_of_pAdicLocal_and_pow_mul {p : ℕ} (hp : Nat.Prime p) {Δ : ℚ}
    (hloc : Δ ∈ pAdicLocalSubring p hp) {K : ℕ} (hpow : (p : ℚ) ^ K * Δ ∈ intSubringRat) :
    Δ ∈ intSubringRat := by
  obtain ⟨z, hz⟩ := mem_intSubringRat_iff.mp hpow
  have hdvd_pk : Δ.den ∣ p ^ K :=
    den_dvd_of_natCast_mul_eq_intCast (by simpa [Nat.cast_pow] using hz.symm)
  have hcop : Nat.Coprime Δ.den (p ^ K) :=
    (hp.coprime_iff_not_dvd.mpr (mem_pAdicLocalSubring_iff.mp hloc)).symm.pow_right K
  have hden1 : Δ.den = 1 := Nat.eq_one_of_dvd_coprimes hcop (dvd_refl Δ.den) hdvd_pk
  refine mem_intSubringRat_iff.mpr ⟨Δ.num, ?_⟩
  have hnd := Rat.num_div_den Δ
  rwa [hden1, Nat.cast_one, div_one] at hnd

private theorem ratAddCharComplex_pPrincipalPart_eq {p : ℕ} (hp : Nat.Prime p) {x r : ℚ}
    (hloc : x - r ∈ pAdicLocalSubring p hp) {K : ℕ} (hpow : (p : ℚ) ^ K * r ∈ intSubringRat) :
    ratAddCharComplex (Multiplicative.ofAdd (pPrincipalPart p hp x)) =
      ratAddCharComplex (Multiplicative.ofAdd r) := by
  obtain ⟨⟨kx, hkx⟩, hloc_x⟩ := pPrincipalPart_props p hp x
  have hΔ_loc := sub_sub_sub_cancel_left r (pPrincipalPart p hp x) x ▸
    (pAdicLocalSubring p hp).sub_mem hloc hloc_x
  have hscale : ∀ {s : ℚ} {a b : ℕ}, (p : ℚ) ^ a * s ∈ intSubringRat →
      (p : ℚ) ^ (a + b) * s ∈ intSubringRat := fun {s a b} hs ↦ by
    rw [pow_add, mul_comm ((p : ℚ) ^ a), mul_assoc]
    exact intSubringRat.mul_mem (by simpa [Nat.cast_pow] using natCast_mem_intSubringRat (p ^ b)) hs
  have hΔ_pow := (mul_sub ((p : ℚ) ^ (kx + K)) (pPrincipalPart p hp x) r).symm ▸
    intSubringRat.sub_mem (hscale hkx) (add_comm K kx ▸ hscale hpow)
  have hΔ_int := mem_intSubringRat_of_pAdicLocal_and_pow_mul hp hΔ_loc hΔ_pow
  rw [show pPrincipalPart p hp x = r + (pPrincipalPart p hp x - r) from (add_sub_cancel r _).symm,
    ofAdd_add, map_mul, ratAddCharComplex_eq_one_of_mem_intSubringRat hΔ_int, mul_one]

/-- Tate's canonical $p$-adic additive character $\psi_p : q \mapsto \exp(2\pi i \{q\}_p)$. -/
@[expose]
noncomputable def pAdicRatAddChar (p : ℕ) (hp : Nat.Prime p) : Multiplicative ℚ →* ℂˣ where
  toFun a := ratAddCharComplex (Multiplicative.ofAdd (pPrincipalPart p hp (Multiplicative.toAdd a)))
  map_one' := by
    simpa using ratAddCharComplex_pPrincipalPart_eq hp (x := 0) (r := 0) (K := 0) (by simp)
      (by simp)
  map_mul' a b := by
    let x := Multiplicative.toAdd a
    let y := Multiplicative.toAdd b
    obtain ⟨⟨kx, hkx⟩, hloc_x⟩ := pPrincipalPart_props p hp x
    obtain ⟨⟨ky, hky⟩, hloc_y⟩ := pPrincipalPart_props p hp y
    have hloc_sum := add_sub_add_comm x y (pPrincipalPart p hp x) (pPrincipalPart p hp y) ▸
      (pAdicLocalSubring p hp).add_mem hloc_x hloc_y
    have hpow_sum : (p : ℚ) ^ (kx + ky) * (pPrincipalPart p hp x + pPrincipalPart p hp y) ∈
        intSubringRat := by
      rw [show (p : ℚ) ^ (kx + ky) * (pPrincipalPart p hp x + pPrincipalPart p hp y) =
          ((p ^ ky : ℕ) : ℚ) * ((p : ℚ) ^ kx * pPrincipalPart p hp x) +
            ((p ^ kx : ℕ) : ℚ) * ((p : ℚ) ^ ky * pPrincipalPart p hp y) by
        push_cast
        ring]
      exact intSubringRat.add_mem (intSubringRat.mul_mem (natCast_mem_intSubringRat (p ^ ky)) hkx)
        (intSubringRat.mul_mem (natCast_mem_intSubringRat (p ^ kx)) hky)
    change ratAddCharComplex (Multiplicative.ofAdd (pPrincipalPart p hp (x + y))) = _
    rw [ratAddCharComplex_pPrincipalPart_eq hp hloc_sum hpow_sum, ofAdd_add, map_mul]

theorem pAdicRatAddChar_eq_one_of_mem_pAdicLocalSubring {p : ℕ} (hp : Nat.Prime p) {x : ℚ}
    (hx : x ∈ pAdicLocalSubring p hp) : pAdicRatAddChar p hp (Multiplicative.ofAdd x) = 1 := by
  change ratAddCharComplex (Multiplicative.ofAdd (pPrincipalPart p hp x)) = 1
  rw [ratAddCharComplex_pPrincipalPart_eq hp (r := 0) (K := 0) (by simpa using hx) (by simp)]
  exact map_one _

theorem pAdicRatAddChar_inv_prime_ne_one {p : ℕ} (hp : Nat.Prime p) :
    pAdicRatAddChar p hp (Multiplicative.ofAdd ((p : ℚ)⁻¹)) ≠ 1 := by
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  change ratAddCharComplex (Multiplicative.ofAdd (pPrincipalPart p hp ((p : ℚ)⁻¹))) ≠ 1
  have h1 : (p : ℚ) ^ 1 * (p : ℚ)⁻¹ ∈ intSubringRat := by
    rw [pow_one, mul_inv_cancel₀ hp_ne]
    exact intSubringRat.one_mem
  rw [ratAddCharComplex_pPrincipalPart_eq hp (r := (p : ℚ)⁻¹) (K := 1) (by simp) h1]
  exact ratAddCharComplex_inv_nat_ne_one hp.two_le

/-- Every prime $p$ makes `pAdicRatAddChar p hp` conductor-zero on `(pAdicLocalSubring p hp, p)`. -/
theorem isConductorZeroChar_pAdicRatAddChar (p : ℕ) (hp : Nat.Prime p) :
    IsConductorZeroChar (pAdicLocalSubring p hp) (p : ℚ) (pAdicRatAddChar p hp) :=
  ⟨fun _ hx ↦ pAdicRatAddChar_eq_one_of_mem_pAdicLocalSubring hp hx, (p : ℚ)⁻¹, by
      rw [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℚ) ≠ 0)]
      exact (pAdicLocalSubring p hp).one_mem,
    pAdicRatAddChar_inv_prime_ne_one hp⟩

/-- Canonical dyadic ($p = 2$) additive character on $\mathbb{Q}$. -/
@[expose]
noncomputable def dyadicAddChar : Multiplicative ℚ →* ℂˣ := pAdicRatAddChar 2 Nat.prime_two

/-- Canonical triadic ($p = 3$) additive character on $\mathbb{Q}$. -/
@[expose]
noncomputable def triadicAddChar : Multiplicative ℚ →* ℂˣ := pAdicRatAddChar 3 Nat.prime_three

theorem isConductorZeroChar_dyadic : IsConductorZeroChar dyadicLocalSubring (2 : ℚ) dyadicAddChar :=
  isConductorZeroChar_pAdicRatAddChar 2 Nat.prime_two

theorem isConductorZeroChar_triadic :
    IsConductorZeroChar triadicLocalSubring (3 : ℚ) triadicAddChar :=
  isConductorZeroChar_pAdicRatAddChar 3 Nat.prime_three

/-- Canonical half-residue-cardinality unit $q_{1/2, p} = \sqrt{p} \in \mathbb{C}^\times$. -/
@[expose] noncomputable def primeHalfUnit (p : ℕ) (hp : Nat.Prime p) : ℂˣ :=
  Units.mk0 (Real.sqrt (p : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hp.pos)))

theorem primeHalfUnit_val (p : ℕ) (hp : Nat.Prime p) :
    (primeHalfUnit p hp : ℂ) = (Real.sqrt (p : ℝ) : ℂ) := rfl

theorem primeHalfUnit_sq (p : ℕ) (hp : Nat.Prime p) :
    (primeHalfUnit p hp : ℂ) ^ 2 = (p : ℂ) := by
  rw [primeHalfUnit_val]
  norm_cast
  exact Real.sq_sqrt (Nat.cast_nonneg p)
end PadicAddChar
/-! ### 2. Group-Level Spherical Whittaker Models and the Canonical Casselman–Shalika Function -/
section SphericalWhittakerModel
open IwahoriWhittakerRecurrence
theorem inv_not_mem_of_isConductorZeroChar {F C : Type*} [Field F] [CommRing C]
    {𝒪 : Subring F} {ϖ : F} (hϖ : ϖ ≠ 0) {ψ : Multiplicative F →* Cˣ}
    (hψ : IsConductorZeroChar 𝒪 ϖ ψ) : ϖ⁻¹ ∉ 𝒪 := by
  intro hinv
  obtain ⟨htriv, x₀, hx₀_mem, hx₀_ne⟩ := hψ
  have hmul : ϖ⁻¹ * (ϖ * x₀) ∈ 𝒪 := 𝒪.mul_mem hinv hx₀_mem
  rw [← mul_assoc, inv_mul_cancel₀ hϖ, one_mul] at hmul
  exact hx₀_ne (htriv x₀ hmul)

private theorem eq_zero_of_zpow_mem_and_neg_mem {F : Type*} [Field F] {𝒪 : Subring F} {ϖ : F}
    (hϖ_mem : ϖ ∈ 𝒪) (hϖ : ϖ ≠ 0) (hinv_not : ϖ⁻¹ ∉ 𝒪) {e : ℤ}
    (hpos : ϖ ^ e ∈ 𝒪) (hneg : ϖ ^ (-e) ∈ 𝒪) : e = 0 := by
  have hno_pos : ∀ {d : ℤ}, 0 < d → ϖ ^ (-d) ∉ 𝒪 := by
    intro d hd hmem
    let m : ℕ := (d - 1).toNat
    have hinv_eq : ϖ⁻¹ = ϖ ^ m * ϖ ^ (-d) := by
      rw [show -d = (-(m : ℤ)) + (-1) by omega, ← zpow_natCast ϖ m, ← zpow_add₀ hϖ,
        add_neg_cancel_left, zpow_neg_one]
    exact hinv_not (hinv_eq ▸ 𝒪.mul_mem (𝒪.pow_mem hϖ_mem m) hmem)
  rcases lt_trichotomy e 0 with hlt | rfl | hgt
  · exact absurd (by rwa [neg_neg] : ϖ ^ (- -e) ∈ 𝒪) (hno_pos (neg_pos.mpr hlt))
  · rfl
  · exact absurd hneg (hno_pos hgt)

private lemma conj_diagCoweight_apply {n : ℕ} {F : Type*} [Field F] {ϖ : F} (hϖ : ϖ ≠ 0)
    (lam₁ lam₂ : Fin n → ℤ) (g : GL (Fin n) F) (i j : Fin n) :
    ((diagCoweight ϖ hϖ lam₂)⁻¹ * g * diagCoweight ϖ hϖ lam₁).1 i j =
      ϖ ^ (-lam₂ i) * g.1 i j * ϖ ^ lam₁ j := by
  have hmat : ((diagCoweight ϖ hϖ lam₂)⁻¹ * g * diagCoweight ϖ hϖ lam₁).1 =
      Matrix.diagonal (fun r ↦ ϖ ^ (-lam₂ r)) * g.1 * Matrix.diagonal (fun r ↦ ϖ ^ lam₁ r) := by
    simp only [Units.val_mul, diagCoweight_inv, diagCoweight_val, Pi.neg_apply]
  rw [congrFun (congrFun hmat i) j, Matrix.mul_diagonal, Matrix.diagonal_mul]

private lemma iwasawa_conj_eq {n : ℕ} {F : Type*} [Field F] {𝒪 : Subring F} {ϖ : F} (hϖ : ϖ ≠ 0)
    {u₁ u₂ : upperUnipotent n F} {lam₁ lam₂ : Fin n → ℤ} {k₁ k₂ : integralGL n 𝒪}
    (heq : u₁.1 * diagCoweight ϖ hϖ lam₁ * k₁.1 = u₂.1 * diagCoweight ϖ hϖ lam₂ * k₂.1) :
    (diagCoweight ϖ hϖ lam₂)⁻¹ * (u₂⁻¹ * u₁).1 * diagCoweight ϖ hϖ lam₁ = (k₂ * k₁⁻¹).1 := by
  simp only [Subgroup.coe_mul, Subgroup.coe_inv]
  calc (diagCoweight ϖ hϖ lam₂)⁻¹ * (u₂.1⁻¹ * u₁.1) * diagCoweight ϖ hϖ lam₁
      = (diagCoweight ϖ hϖ lam₂)⁻¹ * u₂.1⁻¹ * (u₁.1 * diagCoweight ϖ hϖ lam₁ * k₁.1) * k₁.1⁻¹ := by
          group
    _ = (diagCoweight ϖ hϖ lam₂)⁻¹ * u₂.1⁻¹ * (u₂.1 * diagCoweight ϖ hϖ lam₂ * k₂.1) * k₁.1⁻¹ := by
          rw [heq]
    _ = k₂.1 * k₁.1⁻¹ := by group

/-- **Iwasawa Coweight Uniqueness**: `lam` in `u * diagCoweight ϖ hϖ lam * k` is unique. -/
theorem iwasawa_coweight_unique {n : ℕ} {F : Type*} [Field F] {𝒪 : Subring F} {ϖ : F}
    (hϖ_mem : ϖ ∈ 𝒪) (hϖ : ϖ ≠ 0) (hinv_not : ϖ⁻¹ ∉ 𝒪)
    {u₁ u₂ : upperUnipotent n F} {lam₁ lam₂ : Fin n → ℤ} {k₁ k₂ : integralGL n 𝒪}
    (heq : u₁.1 * diagCoweight ϖ hϖ lam₁ * k₁.1 = u₂.1 * diagCoweight ϖ hϖ lam₂ * k₂.1) :
    lam₁ = lam₂ := by
  have hbound : ∀ {v₁ v₂ : upperUnipotent n F} {μ₁ μ₂ : Fin n → ℤ} {c₁ c₂ : integralGL n 𝒪},
      v₁.1 * diagCoweight ϖ hϖ μ₁ * c₁.1 = v₂.1 * diagCoweight ϖ hϖ μ₂ * c₂.1 →
        ∀ i : Fin n, ϖ ^ (μ₁ i - μ₂ i) ∈ 𝒪 := by
    intro v₁ v₂ μ₁ μ₂ c₁ c₂ h i
    have hent := (iwasawa_conj_eq hϖ h).symm ▸ (c₂ * c₁⁻¹).2.1 i i
    rw [conj_diagCoweight_apply hϖ μ₁ μ₂ (v₂⁻¹ * v₁).1 i i,
      upperUnipotent_diag_eq_one (v₂⁻¹ * v₁) i, mul_one, ← zpow_add₀ hϖ,
      show -μ₂ i + μ₁ i = μ₁ i - μ₂ i by omega] at hent
    exact hent
  funext i
  have h₁ := hbound heq i
  have h₂ := hbound heq.symm i
  rw [show lam₂ i - lam₁ i = -(lam₁ i - lam₂ i) by omega] at h₂
  have hzero := eq_zero_of_zpow_mem_and_neg_mem hϖ_mem hϖ hinv_not h₁ h₂
  omega

/-- **Iwasawa Whittaker Profile Well-Definedness** across Iwasawa factorizations. -/
theorem iwasawa_whittakerProfile_wellDefined {n : ℕ} {F C : Type*} [Field F] [CommRing C]
    {𝒪 : Subring F} {ϖ : F} (hϖ_mem : ϖ ∈ 𝒪) (hϖ : ϖ ≠ 0)
    {ψ : Multiplicative F →* Cˣ} (hψ : IsConductorZeroChar 𝒪 ϖ ψ) (q_half : Cˣ)
    (alpha : Fin n → Cˣ) {u₁ u₂ : upperUnipotent n F} {lam₁ lam₂ : Fin n → ℤ}
    {k₁ k₂ : integralGL n 𝒪}
    (heq : u₁.1 * diagCoweight ϖ hϖ lam₁ * k₁.1 = u₂.1 * diagCoweight ϖ hϖ lam₂ * k₂.1) :
    ((whittakerChar ψ u₁).1 : C) * whittakerTorusProfile q_half alpha lam₁ =
      ((whittakerChar ψ u₂).1 : C) * whittakerTorusProfile q_half alpha lam₂ := by
  have hlam_eq := iwasawa_coweight_unique hϖ_mem hϖ (inv_not_mem_of_isConductorZeroChar hϖ hψ) heq
  subst hlam_eq
  by_cases hanti : Antitone lam₁
  · let u := u₂⁻¹ * u₁
    have hconj := iwasawa_conj_eq hϖ heq
    have hsup_mem : ∀ r : Fin (n - 1), u.1.1 ⟨r.1, by omega⟩ ⟨r.1 + 1, by omega⟩ ∈ 𝒪 := by
      intro r
      let i : Fin n := ⟨r.1, by omega⟩
      let j : Fin n := ⟨r.1 + 1, by omega⟩
      let m : ℕ := (lam₁ i - lam₁ j).toNat
      have hm_eq : (m : ℤ) = lam₁ i - lam₁ j :=
        Int.toNat_of_nonneg (sub_nonneg.mpr (hanti (Nat.le_succ r.1)))
      have hent := hconj.symm ▸ (k₂ * k₁⁻¹).2.1 i j
      rw [conj_diagCoweight_apply hϖ lam₁ lam₁ u.1 i j] at hent
      have hprod_mem := 𝒪.mul_mem (𝒪.pow_mem hϖ_mem m) hent
      have hcancel : ϖ ^ m * (ϖ ^ (-lam₁ i) * u.1.1 i j * ϖ ^ lam₁ j) = u.1.1 i j := by
        calc ϖ ^ m * (ϖ ^ (-lam₁ i) * u.1.1 i j * ϖ ^ lam₁ j)
            = (ϖ ^ (m : ℤ) * ϖ ^ (-lam₁ i) * ϖ ^ lam₁ j) * u.1.1 i j := by
                rw [zpow_natCast]
                ring
          _ = ϖ ^ ((m : ℤ) + (-lam₁ i) + lam₁ j) * u.1.1 i j := by
                rw [← zpow_add₀ hϖ, ← zpow_add₀ hϖ]
          _ = u.1.1 i j := by
                rw [show (m : ℤ) + (-lam₁ i) + lam₁ j = 0 by omega, zpow_zero, one_mul]
      rwa [hcancel] at hprod_mem
    have htriv : whittakerChar ψ u = 1 := by
      rw [whittakerChar_apply]
      exact hψ.1 _ (𝒪.sum_mem fun r _ ↦ hsup_mem r)
    rw [map_mul, map_inv, inv_mul_eq_one] at htriv
    rw [htriv]
  · rw [whittakerTorusProfile_of_not_antitone q_half alpha hanti, mul_zero, mul_zero]

/-- **Canonical Group-Level Casselman–Shalika Spherical Whittaker Function** on `GL_n(F)`. -/
@[expose] noncomputable def canonicalWhittaker {n : ℕ} {F : Type*} [Field F]
    (𝒪 : Subring F) (ϖ : F) (hϖ : ϖ ≠ 0) (ψ : Multiplicative F →* ℂˣ)
    (q_half : ℂˣ) (alpha : Fin n → ℂˣ) (g : GL (Fin n) F) : ℂ := by
  classical
  exact if h : ∃ (u : upperUnipotent n F) (lam : Fin n → ℤ) (k : integralGL n 𝒪),
      g = u.1 * diagCoweight ϖ hϖ lam * k.1 then
    ((whittakerChar ψ h.choose).1 : ℂ) * whittakerTorusProfile q_half alpha h.choose_spec.choose
  else 0
section CanonicalWhittakerProps
variable {n : ℕ} {F : Type*} [Field F] {𝒪 : Subring F} {ϖ : F} {ψ : Multiplicative F →* ℂˣ}
theorem canonicalWhittaker_mul_diagCoweight_mul (hϖ_mem : ϖ ∈ 𝒪) (hϖ : ϖ ≠ 0)
    (hψ : IsConductorZeroChar 𝒪 ϖ ψ) (q_half : ℂˣ) (alpha : Fin n → ℂˣ)
    (u : upperUnipotent n F) (lam : Fin n → ℤ) (k : integralGL n 𝒪) :
    canonicalWhittaker 𝒪 ϖ hϖ ψ q_half alpha (u.1 * diagCoweight ϖ hϖ lam * k.1) =
      ((whittakerChar ψ u).1 : ℂ) * whittakerTorusProfile q_half alpha lam := by
  classical
  have hex : ∃ (u₀ : upperUnipotent n F) (lam₀ : Fin n → ℤ) (k₀ : integralGL n 𝒪),
      u.1 * diagCoweight ϖ hϖ lam * k.1 = u₀.1 * diagCoweight ϖ hϖ lam₀ * k₀.1 := ⟨u, lam, k, rfl⟩
  dsimp only [canonicalWhittaker]
  rw [dite_eq_left hex]
  obtain ⟨k₀, hk₀⟩ := hex.choose_spec.choose_spec
  exact (iwasawa_whittakerProfile_wellDefined hϖ_mem hϖ hψ q_half alpha hk₀).symm

@[simp] theorem canonicalWhittaker_diagCoweight (hϖ_mem : ϖ ∈ 𝒪) (hϖ : ϖ ≠ 0)
    (hψ : IsConductorZeroChar 𝒪 ϖ ψ) (q_half : ℂˣ) (alpha : Fin n → ℂˣ) (lam : Fin n → ℤ) :
    canonicalWhittaker 𝒪 ϖ hϖ ψ q_half alpha (diagCoweight ϖ hϖ lam) =
      whittakerTorusProfile q_half alpha lam := by
  have hid : diagCoweight ϖ hϖ lam =
      (1 : upperUnipotent n F).1 * diagCoweight ϖ hϖ lam * (1 : integralGL n 𝒪).1 := by simp
  rw [hid, canonicalWhittaker_mul_diagCoweight_mul hϖ_mem hϖ hψ q_half alpha 1 lam 1,
    map_one, Units.val_one, one_mul]

@[simp] theorem canonicalWhittaker_one (hϖ_mem : ϖ ∈ 𝒪) (hϖ : ϖ ≠ 0)
    (hψ : IsConductorZeroChar 𝒪 ϖ ψ) (q_half : ℂˣ) (alpha : Fin n → ℂˣ) :
    canonicalWhittaker 𝒪 ϖ hϖ ψ q_half alpha 1 = 1 := by
  rw [← diagCoweight_zero ϖ hϖ, canonicalWhittaker_diagCoweight hϖ_mem hϖ hψ q_half alpha 0,
    whittakerTorusProfile_zero]

theorem isSphericalWhittaker_canonicalWhittaker (hϖ_mem : ϖ ∈ 𝒪) (hϖ : ϖ ≠ 0)
    (hψ : IsConductorZeroChar 𝒪 ϖ ψ) (q_half : ℂˣ) (alpha : Fin n → ℂˣ) :
    IsSphericalWhittaker 𝒪 ψ (canonicalWhittaker 𝒪 ϖ hϖ ψ q_half alpha) := by
  classical
  intro u g k
  by_cases hg : ∃ (u₀ : upperUnipotent n F) (lam : Fin n → ℤ) (k₀ : integralGL n 𝒪),
      g = u₀.1 * diagCoweight ϖ hϖ lam * k₀.1
  · obtain ⟨u₀, lam, k₀, rfl⟩ := hg
    have hprod : u.1 * (u₀.1 * diagCoweight ϖ hϖ lam * k₀.1) * k.1 =
        (u * u₀).1 * diagCoweight ϖ hϖ lam * (k₀ * k).1 := by simp [mul_assoc]
    rw [hprod,
      canonicalWhittaker_mul_diagCoweight_mul hϖ_mem hϖ hψ q_half alpha (u * u₀) lam (k₀ * k),
      canonicalWhittaker_mul_diagCoweight_mul hϖ_mem hϖ hψ q_half alpha u₀ lam k₀,
      map_mul, Units.val_mul, mul_assoc]
  · have hprod_not : ¬ ∃ (u₁ : upperUnipotent n F) (lam : Fin n → ℤ) (k₁ : integralGL n 𝒪),
        u.1 * g * k.1 = u₁.1 * diagCoweight ϖ hϖ lam * k₁.1 := by
      rintro ⟨u₁, lam, k₁, heq⟩
      refine hg ⟨u⁻¹ * u₁, lam, k₁ * k⁻¹, ?_⟩
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      calc g = u.1⁻¹ * (u.1 * g * k.1) * k.1⁻¹ := by group
        _ = u.1⁻¹ * (u₁.1 * diagCoweight ϖ hϖ lam * k₁.1) * k.1⁻¹ := by rw [heq]
        _ = u.1⁻¹ * u₁.1 * diagCoweight ϖ hϖ lam * (k₁.1 * k.1⁻¹) := by group
    dsimp only [canonicalWhittaker]
    rw [dite_eq_right hprod_not, dite_eq_right hg, mul_zero]

theorem torusHeckeOp_canonicalWhittaker (hϖ_mem : ϖ ∈ 𝒪) (hϖ : ϖ ≠ 0)
    (hψ : IsConductorZeroChar 𝒪 ϖ ψ) (q_half : ℂˣ) (alpha : Fin n → ℂˣ) (r : ℕ)
    {lam : Fin n → ℤ} (hlam : Antitone lam) : torusHeckeOp q_half r
        (fun mu ↦ canonicalWhittaker 𝒪 ϖ hϖ ψ q_half alpha (diagCoweight ϖ hϖ mu)) lam =
      MvPolynomial.eval (fun i ↦ (alpha i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ r) *
        canonicalWhittaker 𝒪 ϖ hϖ ψ q_half alpha (diagCoweight ϖ hϖ lam) := by
  have hfun : (fun mu ↦ canonicalWhittaker 𝒪 ϖ hϖ ψ q_half alpha (diagCoweight ϖ hϖ mu)) =
      whittakerTorusProfile q_half alpha :=
    funext (canonicalWhittaker_diagCoweight hϖ_mem hϖ hψ q_half alpha)
  rw [hfun, canonicalWhittaker_diagCoweight hϖ_mem hϖ hψ q_half alpha lam]
  exact torusHeckeOp_whittakerTorusProfile q_half alpha r hlam
end CanonicalWhittakerProps
/-- Group-level unramified spherical Whittaker vector on `Matrix.GeneralLinearGroup (Fin n) F`. -/
@[ext]
structure SphericalWhittakerVector (n : ℕ) {F : Type*} [Field F]
    (𝒪 : Subring F) (ϖ : F) (ψ : Multiplicative F →* ℂˣ) (q_half : ℂˣ) (alpha : Fin n → ℂˣ) where
  /-- The group-level spherical Whittaker function `W₀ : GL_n(F) → ℂ`. -/
  W₀ : Matrix.GeneralLinearGroup (Fin n) F → ℂ
  /-- Nonzero uniformizer condition `ϖ ≠ 0`. -/
  uniformizer_ne_zero : ϖ ≠ 0
  /-- `(F, 𝒪, ϖ)` is a uniformizer-valued field. -/
  uniformizerValued : IsUniformizerValuedField 𝒪 ϖ
  /-- Rank-`n` Iwasawa decomposition `GL_n(F) = U_n(F) · A_n(ϖ^ℤ) · GL_n(𝒪)`. -/
  iwasawa : IsIwasawaField n 𝒪 ϖ uniformizer_ne_zero
  /-- Conductor-zero unramified character condition `ψ|_𝒪 = 1` and `ψ|_{ϖ⁻¹ 𝒪} ≠ 1`. -/
  conductorZero : IsConductorZeroChar 𝒪 ϖ ψ
  /-- Left `(U_n(F), ψ_U)`-equivariance and right `GL_n(𝒪)`-invariance on `GL_n(F)`. -/
  spherical : IsSphericalWhittaker 𝒪 ψ W₀
  /-- Identity normalization `W₀ 1 = 1`. -/
  map_one : W₀ 1 = 1
  /-- Minuscule spherical Hecke–Pieri eigenrelations on the coweight torus `diag(ϖ^λ)`. -/
  heckeEigen : ∀ r : ℕ, 1 ≤ r → r ≤ n → ∀ lam : Fin n → ℤ, Antitone lam →
    torusHeckeOp q_half r (fun mu ↦ W₀ (diagCoweight ϖ uniformizer_ne_zero mu)) lam =
      MvPolynomial.eval (fun i ↦ (alpha i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ r) *
        W₀ (diagCoweight ϖ uniformizer_ne_zero lam)

/-- Transparent alias `SphericalWhittakerModel` for `SphericalWhittakerVector` on `GL_n(F)`. -/
abbrev SphericalWhittakerModel (n : ℕ) {F : Type*} [Field F]
    (𝒪 : Subring F) (ϖ : F) (ψ : Multiplicative F →* ℂˣ) (q_half : ℂˣ) (alpha : Fin n → ℂˣ) :
    Type _ := SphericalWhittakerVector n 𝒪 ϖ ψ q_half alpha
section SphericalWhittakerVecDefs
variable {n : ℕ} {F : Type*} [Field F] {𝒪 : Subring F} {ϖ : F} {ψ : Multiplicative F →* ℂˣ}
  {q_half : ℂˣ} {alpha : Fin n → ℂˣ}
/-- Restriction of a `SphericalWhittakerVector` to the coweight torus `diagCoweight ϖ _`. -/
@[expose]
def SphericalWhittakerVector.torusProfile (M : SphericalWhittakerVector n 𝒪 ϖ ψ q_half alpha)
    (lam : Fin n → ℤ) : ℂ := M.W₀ (diagCoweight ϖ M.uniformizer_ne_zero lam)

@[simp] theorem SphericalWhittakerVector.torusProfile_apply
    (M : SphericalWhittakerVector n 𝒪 ϖ ψ q_half alpha) (lam : Fin n → ℤ) :
    M.torusProfile lam = M.W₀ (diagCoweight ϖ M.uniformizer_ne_zero lam) := rfl

theorem SphericalWhittakerVector.torusProfile_zero
    (M : SphericalWhittakerVector n 𝒪 ϖ ψ q_half alpha) : M.torusProfile 0 = 1 := by
  rw [SphericalWhittakerVector.torusProfile_apply, diagCoweight_zero, M.map_one]
end SphericalWhittakerVecDefs
/-- Canonical constructor assembling a `SphericalWhittakerModel` over `(F, 𝒪, ϖ)`. -/
@[expose] noncomputable def canonicalWhittakerModel (n : ℕ) {F : Type*} [Field F]
    {𝒪 : Subring F} {ϖ : F} (hval : IsUniformizerValuedField 𝒪 ϖ)
    {ψ : Multiplicative F →* ℂˣ} (hψ : IsConductorZeroChar 𝒪 ϖ ψ)
    (q_half : ℂˣ) (alpha : Fin n → ℂˣ) : SphericalWhittakerModel n 𝒪 ϖ ψ q_half alpha where
  W₀ := canonicalWhittaker 𝒪 ϖ hval.2.1 ψ q_half alpha
  uniformizer_ne_zero := hval.2.1
  uniformizerValued := hval
  iwasawa := isIwasawaField_of_isUniformizerValuedField hval
  conductorZero := hψ
  spherical := isSphericalWhittaker_canonicalWhittaker hval.1 hval.2.1 hψ q_half alpha
  map_one := canonicalWhittaker_one hval.1 hval.2.1 hψ q_half alpha
  heckeEigen r _ _ _ hlam := torusHeckeOp_canonicalWhittaker hval.1 hval.2.1 hψ q_half alpha r hlam

/-- Canonical rational $p$-adic `SphericalWhittakerModel` on $\mathrm{GL}_n(\mathbb{Q})$. -/
@[expose]
noncomputable def pAdicRatWhittakerModel (n : ℕ) (p : ℕ) (hp : Nat.Prime p) (alpha : Fin n → ℂˣ) :
    SphericalWhittakerModel n (pAdicLocalSubring p hp) (p : ℚ)
      (pAdicRatAddChar p hp) (primeHalfUnit p hp) alpha :=
  canonicalWhittakerModel n (isUniformizerValuedField_pAdicLocalSubring p hp)
    (isConductorZeroChar_pAdicRatAddChar p hp) (primeHalfUnit p hp) alpha

/-- Dyadic ($p = 2$) `SphericalWhittakerVector` on $\mathrm{GL}_n(\mathbb{Q})$. -/
@[expose] noncomputable def dyadicWhittakerVector (n : ℕ) (alpha : Fin n → ℂˣ) :
    SphericalWhittakerVector n dyadicLocalSubring (2 : ℚ)
      dyadicAddChar (primeHalfUnit 2 Nat.prime_two) alpha :=
  pAdicRatWhittakerModel n 2 Nat.prime_two alpha

/-- Triadic ($p = 3$) `SphericalWhittakerVector` on $\mathrm{GL}_n(\mathbb{Q})$. -/
@[expose] noncomputable def triadicWhittakerVector (n : ℕ) (alpha : Fin n → ℂˣ) :
    SphericalWhittakerVector n triadicLocalSubring (3 : ℚ)
      triadicAddChar (primeHalfUnit 3 Nat.prime_three) alpha :=
  pAdicRatWhittakerModel n 3 Nat.prime_three alpha

/-- Dyadic ($p = 2$) `SphericalWhittakerModel` on $\mathrm{GL}_n(\mathbb{Q})$. -/
@[expose] noncomputable def dyadicWhittakerModel (n : ℕ) (alpha : Fin n → ℂˣ) :
    SphericalWhittakerModel n dyadicLocalSubring (2 : ℚ)
      dyadicAddChar (primeHalfUnit 2 Nat.prime_two) alpha := dyadicWhittakerVector n alpha

/-- Triadic ($p = 3$) `SphericalWhittakerModel` on $\mathrm{GL}_n(\mathbb{Q})$. -/
@[expose] noncomputable def triadicWhittakerModel (n : ℕ) (alpha : Fin n → ℂˣ) :
    SphericalWhittakerModel n triadicLocalSubring (3 : ℚ)
      triadicAddChar (primeHalfUnit 3 Nat.prime_three) alpha := triadicWhittakerVector n alpha
end SphericalWhittakerModel
/-! ### 3. Master Casselman–Shalika Unramified Whittaker Formula and Group-Level Uniqueness -/
section MasterCasselmanShalika
private theorem weylTwoRhoExponent_bridge {n : ℕ} (lam : Fin n → ℤ) :
    DominantCoweightSchur.weylTwoRhoExponent lam =
      IwahoriWhittakerRecurrence.weylTwoRhoExponent lam := rfl

private theorem laurentSchur_bridge_iwahori {n : ℕ} {R : Type*} [CommRing R]
    (alpha : Fin n → Rˣ) {lam : Fin n → ℤ} (hlam : Antitone lam) :
    DominantCoweightSchur.laurentSchur alpha lam
        (show DominantCoweightSchur.IsDominantCoweight lam from hlam) =
      IwahoriWhittakerRecurrence.laurentSchur alpha lam := by
  let hdom : DominantCoweightSchur.IsDominantCoweight lam := hlam
  have hm := DominantCoweightSchur.minEntry_le hdom
  rw [IwahoriWhittakerRecurrence.laurentSchur_eq_zpow_mul_of_le alpha hlam
      (DominantCoweightSchur.minEntry lam) hm,
    IwahoriWhittakerRecurrence.normalizedTorusSchur_eq_eval, DominantCoweightSchur.laurentSchur_def]
  refine congrArg (fun μ ↦ _ * MvPolynomial.eval _ (TauCeti.diagramSchurPoly n R μ))
    (YoungDiagram.rowLen_injective (funext fun j ↦ ?_))
  by_cases hj : j < n
  · rw [DominantCoweightSchur.rowLen_coweightBaseDiagram lam hdom ⟨j, hj⟩,
      YoungDiagram.rowLen_ofRowLensFin _ _ ⟨j, hj⟩]
    have hnn : 0 ≤ lam ⟨j, hj⟩ - DominantCoweightSchur.minEntry lam := sub_nonneg.mpr (hm ⟨j, hj⟩)
    omega
  · rw [DominantCoweightSchur.rowLen_coweightBaseDiagram_eq_zero_of_le lam hdom (Nat.not_lt.mp hj),
      YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ _ (Nat.not_lt.mp hj)]

private theorem whittakerTorusProfile_eq_borel_mul_dominantSchur {n : ℕ} {R : Type*} [CommRing R]
    (q_half : Rˣ) (alpha : Fin n → Rˣ) (lam : Fin n → ℤ) :
    IwahoriWhittakerRecurrence.whittakerTorusProfile q_half alpha lam =
      (DominantCoweightSchur.algBorelHalfModulus q_half lam : R) *
        DominantCoweightSchur.dominantSchurOrZero alpha lam := by
  by_cases hlam : Antitone lam
  · let hdom : DominantCoweightSchur.IsDominantCoweight lam := hlam
    rw [DominantCoweightSchur.dominantSchurOrZero_of_dominant alpha hdom,
      DominantCoweightSchur.algBorelHalfModulus_def, weylTwoRhoExponent_bridge,
      laurentSchur_bridge_iwahori alpha hlam]
    change (if Antitone lam then _ else 0) = _
    exact ite_eq_left hlam
  · have hndom : ¬ DominantCoweightSchur.IsDominantCoweight lam := hlam
    rw [IwahoriWhittakerRecurrence.whittakerTorusProfile_of_not_antitone q_half alpha hlam,
      DominantCoweightSchur.dominantSchurOrZero_of_not_dominant alpha hndom, mul_zero]
section ModelTheorems
variable {n : ℕ} {F : Type*} [Field F] {𝒪 : Subring F} {ϖ : F} {ψ : Multiplicative F →* ℂˣ}
  {q_half : ℂˣ} {alpha : Fin n → ℂˣ}
/-- **Casselman–Shalika Non-Dominant Vanishing for Any Spherical Whittaker Model**. -/
theorem SphericalWhittakerVector.diagCoweight_eq_zero_of_not_antitone
    (M : SphericalWhittakerModel n 𝒪 ϖ ψ q_half alpha) {lam : Fin n → ℤ} (hndom : ¬ Antitone lam) :
    M.W₀ (diagCoweight ϖ M.uniformizer_ne_zero lam) = 0 :=
  casselman_shalika_non_dominant_vanishing
    M.uniformizerValued.1 M.uniformizer_ne_zero M.conductorZero M.spherical hndom

theorem SphericalWhittakerVector.torusProfile_eq_whittakerTorusProfile
    (M : SphericalWhittakerModel n 𝒪 ϖ ψ q_half alpha) :
    M.torusProfile = IwahoriWhittakerRecurrence.whittakerTorusProfile q_half alpha :=
  IwahoriWhittakerRecurrence.eq_whittakerTorusProfile_of_torusHeckeOp q_half alpha
    M.torusProfile_zero (fun _ hndom ↦ M.diagCoweight_eq_zero_of_not_antitone hndom)
    (fun r hr1 hrn lam hlam ↦ M.heckeEigen r hr1 hrn lam hlam)

/-- **Master Casselman–Shalika Unramified Whittaker Formula on Dominant Coweights**. -/
theorem casselmanShalika_formula (M : SphericalWhittakerModel n 𝒪 ϖ ψ q_half alpha)
    {lam : Fin n → ℤ} (hlam : Antitone lam) : M.W₀ (diagCoweight ϖ M.uniformizer_ne_zero lam) =
      (DominantCoweightSchur.algBorelHalfModulus q_half lam : ℂ) *
        DominantCoweightSchur.laurentSchur alpha lam
          (show DominantCoweightSchur.IsDominantCoweight lam from hlam) := by
  have hprof := congrFun M.torusProfile_eq_whittakerTorusProfile lam
  rw [SphericalWhittakerVector.torusProfile_apply, whittakerTorusProfile_eq_borel_mul_dominantSchur,
    DominantCoweightSchur.dominantSchurOrZero_of_dominant alpha
      (show DominantCoweightSchur.IsDominantCoweight lam from hlam)] at hprof
  exact hprof

/-- **Totalized Torus Casselman–Shalika Formula** across all coweights `lam : Fin n → ℤ`. -/
theorem casselmanShalika_torus_all (M : SphericalWhittakerModel n 𝒪 ϖ ψ q_half alpha)
    (lam : Fin n → ℤ) : M.W₀ (diagCoweight ϖ M.uniformizer_ne_zero lam) =
      (DominantCoweightSchur.algBorelHalfModulus q_half lam : ℂ) *
        DominantCoweightSchur.dominantSchurOrZero alpha lam := by
  have hprof := congrFun M.torusProfile_eq_whittakerTorusProfile lam
  rwa [SphericalWhittakerVector.torusProfile_apply,
    whittakerTorusProfile_eq_borel_mul_dominantSchur] at hprof

/-- **Global Iwasawa Casselman–Shalika Formula** on `g = u * diagCoweight ϖ _ lam * k`. -/
theorem casselmanShalika_iwasawa_formula (M : SphericalWhittakerModel n 𝒪 ϖ ψ q_half alpha)
    (u : upperUnipotent n F) (lam : Fin n → ℤ) (k : integralGL n 𝒪) :
    M.W₀ (u.1 * diagCoweight ϖ M.uniformizer_ne_zero lam * k.1) =
      ((whittakerChar ψ u).1 : ℂ) * (DominantCoweightSchur.algBorelHalfModulus q_half lam : ℂ) *
        DominantCoweightSchur.dominantSchurOrZero alpha lam := by
  rw [M.spherical u (diagCoweight ϖ M.uniformizer_ne_zero lam) k,
    casselmanShalika_torus_all M lam, mul_assoc]

theorem sphericalWhittakerModel_eq_canonicalWhittaker
    (M : SphericalWhittakerModel n 𝒪 ϖ ψ q_half alpha) :
    M.W₀ = canonicalWhittaker 𝒪 ϖ M.uniformizer_ne_zero ψ q_half alpha := by
  funext g
  obtain ⟨u, lam, k, rfl⟩ := M.iwasawa g
  rw [casselmanShalika_iwasawa_formula M u lam k,
    canonicalWhittaker_mul_diagCoweight_mul M.uniformizerValued.1 M.uniformizer_ne_zero
      M.conductorZero q_half alpha u lam k,
    whittakerTorusProfile_eq_borel_mul_dominantSchur, mul_assoc]

theorem sphericalWhittakerModel_unique_W₀ (M₁ M₂ : SphericalWhittakerModel n 𝒪 ϖ ψ q_half alpha) :
    M₁.W₀ = M₂.W₀ := by
  rw [sphericalWhittakerModel_eq_canonicalWhittaker M₁,
    sphericalWhittakerModel_eq_canonicalWhittaker M₂]

/-- **Uniqueness of `SphericalWhittakerModel`** (`M₁ = M₂`). -/
theorem sphericalWhittakerModel_unique (M₁ M₂ : SphericalWhittakerModel n 𝒪 ϖ ψ q_half alpha) :
    M₁ = M₂ := SphericalWhittakerVector.ext (sphericalWhittakerModel_unique_W₀ M₁ M₂)
end ModelTheorems
end MasterCasselmanShalika
/-! ### 4. Five-Way Equivalence of the Casselman–Shalika Torus Value -/
section FiveWayEquivalence
open DemazureLusztigOperator
theorem laurentSchur_eq_weylBialternant {n : ℕ} {K : Type*} [Field K]
    (alpha : Fin n → Kˣ) {lam : Fin n → ℤ} (hlam : Antitone lam) :
    DominantCoweightSchur.laurentSchur alpha lam
        (show DominantCoweightSchur.IsDominantCoweight lam from hlam) =
      WeylBialternantSum.laurentSchur (fun i ↦ (alpha i : K)) lam := by
  let hdom : DominantCoweightSchur.IsDominantCoweight lam := hlam
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : lam = 0 := Subsingleton.elim _ _
    rw [WeylBialternantSum.laurentSchur_zero_rank]
    exact DominantCoweightSchur.laurentSchur_zero alpha
  · change DominantCoweightSchur.laurentSchur alpha lam hdom =
      WeylBialternantSum.laurentSchur (fun i ↦ (alpha i : K)) lam
    rw [DominantCoweightSchur.laurentSchur_def, WeylBialternantSum.laurentSchur_def]
    have hsh : DominantCoweightSchur.minEntry lam = WeylBialternantSum.coweightShift lam := by
      rw [DominantCoweightSchur.minEntry_of_pos hn]
      change lam ⟨n - 1, _⟩ = if h : 0 < n then lam ⟨n - 1, Nat.sub_lt h Nat.one_pos⟩ else 0
      rw [dite_eq_left hn]
    have hdiag : DominantCoweightSchur.coweightBaseDiagram lam hdom =
        WeylBialternantSum.coweightDiagram lam :=
      YoungDiagram.rowLen_injective (funext fun i ↦ if hi : i < n then by
        rw [DominantCoweightSchur.rowLen_coweightBaseDiagram lam hdom ⟨i, hi⟩,
          WeylBialternantSum.rowLen_coweightDiagram_of_antitone hlam ⟨i, hi⟩, hsh]
        rfl
      else by
        rw [DominantCoweightSchur.rowLen_coweightBaseDiagram_eq_zero_of_le lam hdom
          (Nat.not_lt.mp hi), YoungDiagram.rowLen_eq_zero_of_colLen_le
            ((WeylBialternantSum.colLen_zero_coweightDiagram_le lam).trans (Nat.not_lt.mp hi))])
    rw [hdiag, hsh, Units.val_zpow_eq_zpow_val, Units.coe_prod]

theorem laurentSchur_eq_explicitRankComplex {n : ℕ} (alpha : Fin n → ℂˣ)
    {lam : Fin n → ℤ} (hlam : Antitone lam) : DominantCoweightSchur.laurentSchur alpha lam
        (show DominantCoweightSchur.IsDominantCoweight lam from hlam) =
      ExplicitRankSpecializations.laurentSchurComplex (fun i ↦ (alpha i : ℂ)) lam hlam := by
  let hdom : DominantCoweightSchur.IsDominantCoweight lam := hlam
  cases n with
  | zero =>
    obtain rfl : lam = fun _ ↦ 0 := Subsingleton.elim _ _
    rw [ExplicitRankSpecializations.laurentSchurComplex_zero]
    exact DominantCoweightSchur.laurentSchur_zero alpha
  | succ m =>
    change DominantCoweightSchur.laurentSchur alpha lam hdom = _
    rw [DominantCoweightSchur.laurentSchur_def,
      ExplicitRankSpecializations.laurentSchurComplex_def,
      ExplicitRankSpecializations.coweightBaseDiagram_def]
    have hsh : DominantCoweightSchur.minEntry lam =
        TauCeti.DominantWeight.detShift ⟨lam, hlam⟩ := by
      rw [DominantCoweightSchur.minEntry_succ, TauCeti.DominantWeight.detShift_succ]
    have hdiag : DominantCoweightSchur.coweightBaseDiagram lam hdom =
        TauCeti.DominantWeight.detShiftShape ⟨lam, hlam⟩ :=
      YoungDiagram.rowLen_injective (funext fun i ↦ if hi : i < m + 1 then by
        rw [DominantCoweightSchur.rowLen_coweightBaseDiagram lam hdom ⟨i, hi⟩, hsh]
        exact (TauCeti.DominantWeight.rowLen_detShiftShape ⟨lam, hlam⟩ ⟨i, hi⟩).symm
      else by
        rw [DominantCoweightSchur.rowLen_coweightBaseDiagram_eq_zero_of_le lam hdom
          (Nat.not_lt.mp hi),
          TauCeti.DominantWeight.rowLen_detShiftShape_eq_zero_of_le ⟨lam, hlam⟩ (Nat.not_lt.mp hi)])
    rw [hsh, hdiag, Units.val_zpow_eq_zpow_val, Units.coe_prod]

/-- **Five-Way Equivalence of the Casselman–Shalika Torus Value** on dominant coweights. -/
theorem casselmanShalika_fiveWay_equivalence {n : ℕ} {F : Type*} [Field F]
    {𝒪 : Subring F} {ϖ : F} {ψ : Multiplicative F →* ℂˣ} {q_half : ℂˣ} {alpha : Fin n → ℂˣ}
    (M : SphericalWhittakerModel n 𝒪 ϖ ψ q_half alpha)
    {qInv : ℂ} (hreg : WeylBialternantSum.IsRegularSatake (fun i ↦ (alpha i : ℂ)))
    (hnorm : WeylBialternantSum.csNormalizingFactor qInv (fun i ↦ (alpha i : ℂ)) ≠ 0)
    {lam : Fin n → ℤ} (hlam : Antitone lam) :
    let val := M.W₀ (diagCoweight ϖ M.uniformizer_ne_zero lam)
    let δ := (DominantCoweightSchur.algBorelHalfModulus q_half lam : ℂ)
    let α_ℂ : Fin n → ℂ := fun i ↦ (alpha i : ℂ)
    val = δ * DominantCoweightSchur.laurentSchur alpha lam
        (show DominantCoweightSchur.IsDominantCoweight lam from hlam) ∧
      val = IwahoriWhittakerRecurrence.whittakerTorusProfile q_half alpha lam ∧
      val = δ * (WeylBialternantSum.csUnnormalizedWeylSum qInv α_ℂ lam /
        WeylBialternantSum.csNormalizingFactor qInv α_ℂ) ∧
      val = δ * WeylBialternantSum.weylCharacterSum α_ℂ lam ∧
      val = δ * ExplicitRankSpecializations.laurentSchurComplex α_ℂ lam hlam := by
  intro val δ α_ℂ
  dsimp only [val, δ, α_ℂ]
  have hcs := casselmanShalika_formula M hlam
  have hiw := congrFun M.torusProfile_eq_whittakerTorusProfile lam
  rw [SphericalWhittakerVector.torusProfile_apply] at hiw
  refine ⟨hcs, hiw, ?_, ?_, ?_⟩
  · rw [hcs, laurentSchur_eq_weylBialternant alpha hlam,
      ← WeylBialternantSum.csNormalized_eq_laurentSchur hreg hnorm hlam]
  · rw [hcs, laurentSchur_eq_weylBialternant alpha hlam,
      WeylBialternantSum.weylCharacterSum_eq_laurentSchur hreg hlam]
  · rw [hcs, laurentSchur_eq_explicitRankComplex alpha hlam]

/-- **Demazure–Lusztig Polynomial Hecke Eigenfunction Bridge** on dominant coweights. -/
theorem casselmanShalika_heckePolynomialRep_eigen {n : ℕ} {F : Type*} [Field F]
    {𝒪 : Subring F} {ϖ : F} {ψ : Multiplicative F →* ℂˣ} {q_half : ℂˣ} {alpha : Fin n → ℂˣ}
    (M : SphericalWhittakerModel n 𝒪 ϖ ψ q_half alpha)
    {lam : Fin n → ℤ} (hlam : Antitone lam) (i : Fin (n - 1)) :
    let hdom : DominantCoweightSchur.IsDominantCoweight lam := hlam
    let P := TauCeti.diagramSchurPoly n ℂ (DominantCoweightSchur.coweightBaseDiagram lam hdom)
    heckePolynomialRep ℂ q_half n (TauCeti.TypeAHeckeAlgebra.T q_half i) P = (q_half : ℂ) • P ∧
      isobaricDemazure ℂ i P = P ∧
      M.W₀ (diagCoweight ϖ M.uniformizer_ne_zero lam) =
        (DominantCoweightSchur.algBorelHalfModulus q_half lam : ℂ) *
          (((∏ j : Fin n, alpha j) ^ DominantCoweightSchur.minEntry lam : ℂˣ) : ℂ) *
          MvPolynomial.eval (fun j ↦ (alpha j : ℂ)) P := by
  intro hdom P
  refine ⟨heckePolynomialRep_T_diagramSchurPoly ℂ q_half n i _,
    isobaricDemazure_diagramSchurPoly ℂ i _, ?_⟩
  rw [casselmanShalika_formula M hlam]
  change (DominantCoweightSchur.algBorelHalfModulus q_half lam : ℂ) *
      DominantCoweightSchur.laurentSchur alpha lam hdom = _
  rw [DominantCoweightSchur.laurentSchur_def, mul_assoc]

/-- **Rank-2 Isobaric Demazure Generation of the Casselman–Shalika Torus Value**. -/
theorem casselmanShalika_eq_isobaricDemazure_gl2 {F : Type*} [Field F]
    {𝒪 : Subring F} {ϖ : F} {ψ : Multiplicative F →* ℂˣ} {q_half : ℂˣ} {alpha : Fin 2 → ℂˣ}
    (M : SphericalWhittakerModel 2 𝒪 ϖ ψ q_half alpha) (b : ℤ) (d : ℕ) :
    M.W₀ (diagCoweight ϖ M.uniformizer_ne_zero ![b + (d : ℤ), b]) =
      (DominantCoweightSchur.algBorelHalfModulus q_half (![b + (d : ℤ), b] : Fin 2 → ℤ) : ℂ) *
        (((alpha 0 * alpha 1) ^ b : ℂˣ) : ℂ) * MvPolynomial.eval (fun i ↦ (alpha i : ℂ))
          (isobaricDemazure ℂ (0 : Fin (2 - 1)) ((X 0 : MvPolynomial (Fin 2) ℂ) ^ d)) := by
  have hlam : Antitone (![b + (d : ℤ), b] : Fin 2 → ℤ) :=
    ExplicitRankSpecializations.finTwo_antitone (by omega)
  let hdom : DominantCoweightSchur.IsDominantCoweight (![b + (d : ℤ), b] : Fin 2 → ℤ) := hlam
  let μ := DominantCoweightSchur.coweightBaseDiagram (![b + (d : ℤ), b] : Fin 2 → ℤ) hdom
  have hmin : DominantCoweightSchur.minEntry (![b + (d : ℤ), b] : Fin 2 → ℤ) = b := rfl
  have hr0 : μ.rowLen 0 = d := by
    have h0 : μ.rowLen 0 = (b + (d : ℤ) - DominantCoweightSchur.minEntry ![b + (d : ℤ), b]).toNat :=
      DominantCoweightSchur.rowLen_coweightBaseDiagram _ hdom 0
    rw [hmin] at h0
    omega
  have hr1 : μ.rowLen 1 = 0 := by
    have h1 : μ.rowLen 1 = (b - DominantCoweightSchur.minEntry ![b + (d : ℤ), b]).toNat :=
      DominantCoweightSchur.rowLen_coweightBaseDiagram _ hdom 1
    rwa [hmin, sub_self, Int.toNat_zero] at h1
  have hdem := isobaricDemazure_fin_two_eq_diagramSchurPoly ℂ μ
    (DominantCoweightSchur.colLen_zero_coweightBaseDiagram_le _ hdom)
  rw [hr0, hr1, pow_zero, mul_one] at hdem
  rw [casselmanShalika_formula M hlam]
  change _ * DominantCoweightSchur.laurentSchur alpha (![b + (d : ℤ), b] : Fin 2 → ℤ) hdom = _
  rw [DominantCoweightSchur.laurentSchur_def, Fin.prod_univ_two, hmin, ← hdem, mul_assoc]
end FiveWayEquivalence
/-! ### 5. Symmetries, Rank $1, 2, 3$ Specializations, and Ramanujan–Deligne Bounds -/
section SymmetriesLowRankAndBounds
section GeneralRankSymmetries
variable {n : ℕ} {F : Type*} [Field F] {𝒪 : Subring F} {ϖ : F} {ψ : Multiplicative F →* ℂˣ}
  {q_half : ℂˣ} {alpha : Fin n → ℂˣ}
/-- **Central-Character Shift Covariance**: `W₀(diag(ϖ^{λ + c·1})) = (∏ α_i)^c W₀(diag(ϖ^λ))`. -/
theorem casselmanShalika_central_shift (M : SphericalWhittakerModel n 𝒪 ϖ ψ q_half alpha) (c : ℤ)
    (lam : Fin n → ℤ) :
    M.W₀ (diagCoweight ϖ M.uniformizer_ne_zero (DominantCoweightSchur.shiftCoweight c lam)) =
      (((∏ i : Fin n, alpha i) ^ c : ℂˣ) : ℂ) *
        M.W₀ (diagCoweight ϖ M.uniformizer_ne_zero lam) := by
  have h1 := congrFun M.torusProfile_eq_whittakerTorusProfile
    (DominantCoweightSchur.shiftCoweight c lam)
  have h2 := congrFun M.torusProfile_eq_whittakerTorusProfile lam
  rw [SphericalWhittakerVector.torusProfile_apply] at h1 h2
  rw [h1, h2]
  exact IwahoriWhittakerRecurrence.whittakerTorusProfile_add_const q_half alpha lam c

/-- **Weyl $S_n$-Invariance Across $\mathrm{GL}_n(F)$**: permuting `alpha` leaves `W₀` invariant. -/
theorem casselmanShalika_weyl_invariance (w : Equiv.Perm (Fin n))
    (M : SphericalWhittakerModel n 𝒪 ϖ ψ q_half alpha)
    (Mw : SphericalWhittakerModel n 𝒪 ϖ ψ q_half (alpha ∘ w)) : Mw.W₀ = M.W₀ := by
  refine sphericalWhittaker_eq_of_dominant_of_isIwasawaField M.uniformizerValued.1
    M.uniformizer_ne_zero M.iwasawa M.conductorZero Mw.spherical M.spherical fun lam hlam ↦ ?_
  have hw : Mw.W₀ (diagCoweight ϖ M.uniformizer_ne_zero lam) =
      Mw.W₀ (diagCoweight ϖ Mw.uniformizer_ne_zero lam) := rfl
  rw [hw, casselmanShalika_formula Mw hlam, casselmanShalika_formula M hlam,
    DominantCoweightSchur.laurentSchur_comp_perm alpha w lam
      (show DominantCoweightSchur.IsDominantCoweight lam from hlam)]

/-- **Contragredient Duality**: `α ↦ α⁻¹` sends `W₀(diag(ϖ^λ))` to `W₀(diag(ϖ^{λ^∨}))`. -/
theorem casselmanShalika_contragredient_duality (M : SphericalWhittakerModel n 𝒪 ϖ ψ q_half alpha)
    (M_dual : SphericalWhittakerModel n 𝒪 ϖ ψ q_half (fun i ↦ (alpha i)⁻¹)) (lam : Fin n → ℤ) :
    M_dual.W₀ (diagCoweight ϖ M_dual.uniformizer_ne_zero lam) =
      M.W₀ (diagCoweight ϖ M.uniformizer_ne_zero
        (DominantCoweightSchur.contragredientCoweight lam)) := by
  rw [casselmanShalika_torus_all M_dual lam,
    casselmanShalika_torus_all M (DominantCoweightSchur.contragredientCoweight lam),
    DominantCoweightSchur.algBorelHalfModulus_contragredientCoweight,
    DominantCoweightSchur.dominantSchurOrZero_inv_eq_contragredient]
end GeneralRankSymmetries
section LowRankFormulas
open ExplicitRankSpecializations
variable {F : Type*} [Field F] {𝒪 : Subring F} {ϖ : F} {ψ : Multiplicative F →* ℂˣ} {q_half : ℂˣ}
/-- **Explicit $\mathrm{GL}_1$ Casselman–Shalika Specialization**: `W₀(diag(ϖ^m)) = α_0^m`. -/
theorem casselmanShalika_gl1 {alpha : Fin 1 → ℂˣ}
    (M : SphericalWhittakerModel 1 𝒪 ϖ ψ q_half alpha) (m : ℤ) :
    M.W₀ (diagCoweight ϖ M.uniformizer_ne_zero ![m]) = gl1WhittakerValue (alpha 0 : ℂ) m ∧
      gl1WhittakerValue (alpha 0 : ℂ) m = (alpha 0 : ℂ) ^ m := by
  let hdom := DominantCoweightSchur.isDominantCoweight_fin_one ![m]
  refine ⟨?_, gl1WhittakerValue_def (alpha 0 : ℂ) m⟩
  rw [casselmanShalika_formula M hdom, DominantCoweightSchur.algBorelHalfModulus_def,
    DominantCoweightSchur.laurentSchur_fin_one alpha ![m]]
  have hrho : DominantCoweightSchur.weylTwoRhoExponent (![m] : Fin 1 → ℤ) = 0 := by
    rw [DominantCoweightSchur.weylTwoRhoExponent_def, Fin.sum_univ_one]
    simp
  rw [hrho, neg_zero, zpow_zero, Units.val_one, one_mul, gl1WhittakerValue_def,
    Matrix.cons_val_zero, Units.val_zpow_eq_zpow_val]

/-- **Explicit $\mathrm{GL}_2$ Casselman–Shalika Specialization** across all `a, b ∈ ℤ`. -/
theorem casselmanShalika_gl2 {alpha : Fin 2 → ℂˣ}
    (M : SphericalWhittakerModel 2 𝒪 ϖ ψ q_half alpha) (a b : ℤ) :
    M.W₀ (diagCoweight ϖ M.uniformizer_ne_zero ![a, b]) =
      gl2WhittakerValue (q_half : ℂ) (alpha 0 : ℂ) (alpha 1 : ℂ) a b := by
  rcases lt_or_ge a b with hab | hab
  · have hndom : ¬ Antitone (![a, b] : Fin 2 → ℤ) := fun h ↦
      not_le_of_gt hab (h (show (0 : Fin 2) ≤ 1 by simp))
    rw [M.diagCoweight_eq_zero_of_not_antitone hndom, gl2WhittakerValue_of_lt _ _ _ hab]
  · have hlam : Antitone (![a, b] : Fin 2 → ℤ) := finTwo_antitone hab
    rw [casselmanShalika_formula M hlam, laurentSchur_eq_explicitRankComplex alpha hlam,
      DominantCoweightSchur.algBorelHalfModulus_def, Units.val_zpow_eq_zpow_val,
      DominantCoweightSchur.weylTwoRhoExponent_def,
      ← ExplicitRankSpecializations.weylTwoRhoExponent_def,
      gl2WhittakerValue_eq_laurentSchurComplex (q_half : ℂ) (alpha 0 : ℂ) (alpha 1 : ℂ) hab]
    rw [show (fun i : Fin 2 ↦ (alpha i : ℂ)) = ![(alpha 0 : ℂ), (alpha 1 : ℂ)] from
      List.ofFn_inj.mp rfl]

theorem casselmanShalika_gl2_hecke_recurrence {alpha : Fin 2 → ℂˣ}
    (M : SphericalWhittakerModel 2 𝒪 ϖ ψ q_half alpha) (d : ℕ) :
    (q_half : ℂ) ^ 2 * M.W₀ (diagCoweight ϖ M.uniformizer_ne_zero ![(d : ℤ) + 1, 0]) +
      ((alpha 0 : ℂ) * (alpha 1 : ℂ)) *
        M.W₀ (diagCoweight ϖ M.uniformizer_ne_zero ![(d : ℤ) - 1, 0]) =
      (q_half : ℂ) * ((alpha 0 : ℂ) + (alpha 1 : ℂ)) *
        M.W₀ (diagCoweight ϖ M.uniformizer_ne_zero ![(d : ℤ), 0]) := by
  rw [casselmanShalika_gl2 M ((d : ℤ) + 1) 0, casselmanShalika_gl2 M ((d : ℤ) - 1) 0,
    casselmanShalika_gl2 M (d : ℤ) 0]
  exact gl2WhittakerValue_hecke_recurrence q_half.ne_zero (alpha 0 : ℂ) (alpha 1 : ℂ) d

/-- **Explicit $\mathrm{GL}_3$ Casselman–Shalika Specialization** across all `a, b, c ∈ ℤ`. -/
theorem casselmanShalika_gl3 {alpha : Fin 3 → ℂˣ}
    (M : SphericalWhittakerModel 3 𝒪 ϖ ψ q_half alpha) (a b c : ℤ) :
    M.W₀ (diagCoweight ϖ M.uniformizer_ne_zero ![a, b, c]) =
      gl3WhittakerValue (q_half : ℂ) (alpha 0 : ℂ) (alpha 1 : ℂ) (alpha 2 : ℂ) a b c := by
  by_cases hdom : c ≤ b ∧ b ≤ a
  · have hlam : Antitone (![a, b, c] : Fin 3 → ℤ) := finThree_antitone hdom.2 hdom.1
    rw [casselmanShalika_formula M hlam, laurentSchur_eq_explicitRankComplex alpha hlam,
      DominantCoweightSchur.algBorelHalfModulus_def, Units.val_zpow_eq_zpow_val,
      DominantCoweightSchur.weylTwoRhoExponent_def,
      ← ExplicitRankSpecializations.weylTwoRhoExponent_def]
    rw [show (fun i : Fin 3 ↦ (alpha i : ℂ)) = ![(alpha 0 : ℂ), (alpha 1 : ℂ), (alpha 2 : ℂ)] from
      List.ofFn_inj.mp rfl]
    change _ = if hcba : c ≤ b ∧ b ≤ a then _ else 0
    rw [dite_eq_left hdom]
  · have hndom : ¬ Antitone (![a, b, c] : Fin 3 → ℤ) := fun hant ↦
      hdom ⟨hant (show (1 : Fin 3) ≤ 2 by simp), hant (show (0 : Fin 3) ≤ 1 by simp)⟩
    rw [M.diagCoweight_eq_zero_of_not_antitone hndom,
      gl3WhittakerValue_of_not_dominant _ _ _ _ hdom]

theorem casselmanShalika_gl3_adjoint_defect {alpha : Fin 3 → ℂˣ}
    (M : SphericalWhittakerModel 3 𝒪 ϖ ψ q_half alpha) :
    ((q_half : ℂ) ^ 2) ^ 2 * M.W₀ (diagCoweight ϖ M.uniformizer_ne_zero ![2, 1, 0]) =
      ((q_half : ℂ) ^ 2) ^ 2 * M.W₀ (diagCoweight ϖ M.uniformizer_ne_zero ![1, 0, 0]) *
          M.W₀ (diagCoweight ϖ M.uniformizer_ne_zero ![1, 1, 0]) -
        M.W₀ (diagCoweight ϖ M.uniformizer_ne_zero ![1, 1, 1]) := by
  rw [casselmanShalika_gl3 M 2 1 0, casselmanShalika_gl3 M 1 0 0,
    casselmanShalika_gl3 M 1 1 0, casselmanShalika_gl3 M 1 1 1]
  exact gl3WhittakerValue_adjoint_hecke_defect
    q_half.ne_zero (alpha 0 : ℂ) (alpha 1 : ℂ) (alpha 2 : ℂ)
end LowRankFormulas
theorem norm_eq_sqrt_of_sq_eq_real {z : ℂ} {q : ℝ} (hq : 0 ≤ q) (hsq : z ^ 2 = (q : ℂ)) :
    ‖z‖ = Real.sqrt q := by
  have hnorm_sq : ‖z‖ ^ 2 = (Real.sqrt q) ^ 2 := by
    rw [← norm_pow, hsq, Complex.norm_real, Real.norm_of_nonneg hq, Real.sq_sqrt hq]
  nlinarith [norm_nonneg z, Real.sqrt_nonneg q]

private lemma norm_algBorelHalfModulus_eq_rpow {n : ℕ} {q_half : ℂˣ} {q : ℝ} (hq : 0 < q)
    (hsq : (q_half : ℂ) ^ 2 = (q : ℂ)) (lam : Fin n → ℤ) :
    ‖(DominantCoweightSchur.algBorelHalfModulus q_half lam : ℂ)‖ =
      q ^ (-(DominantCoweightSchur.weylTwoRhoExponent lam : ℝ) / 2) := by
  rw [DominantCoweightSchur.algBorelHalfModulus_def, Units.val_zpow_eq_zpow_val, norm_zpow,
    norm_eq_sqrt_of_sq_eq_real hq.le hsq, Real.sqrt_eq_rpow,
    ← Real.rpow_intCast (q ^ ((1 : ℝ) / 2)), ← Real.rpow_mul hq.le]
  congr 1
  push_cast
  ring
section RamanujanBounds
open ExplicitRankSpecializations
variable {n : ℕ} {F : Type*} [Field F] {𝒪 : Subring F} {ϖ : F} {ψ : Multiplicative F →* ℂˣ}
  {q_half : ℂˣ}
/-- **Sharp General-Rank Ramanujan–Deligne Bound on `GL_n(F)`**. -/
theorem casselmanShalika_ramanujan_bound {alpha : Fin n → ℂˣ}
    (M : SphericalWhittakerModel n 𝒪 ϖ ψ q_half alpha) {q : ℝ} (hq : 0 < q)
    (hsq : (q_half : ℂ) ^ 2 = (q : ℂ)) (htemp : IsTemperedSatake (fun i ↦ (alpha i : ℂ)))
    {lam : Fin n → ℤ} (hlam : Antitone lam) : ‖M.W₀ (diagCoweight ϖ M.uniformizer_ne_zero lam)‖ ≤
      q ^ (-(DominantCoweightSchur.weylTwoRhoExponent lam : ℝ) / 2) *
        (TauCeti.weylDimension ⟨lam, hlam⟩ : ℝ) := by
  rw [casselmanShalika_formula M hlam, laurentSchur_eq_explicitRankComplex alpha hlam, norm_mul,
    norm_algBorelHalfModulus_eq_rpow hq hsq lam]
  have hschur := norm_laurentSchurComplex_le_of_isTemperedSatake htemp lam hlam
  rw [card_boundedSSYT_coweightBaseDiagram_eq_weylDimension lam hlam] at hschur
  exact mul_le_mul_of_nonneg_left hschur (Real.rpow_pos_of_pos hq _).le

theorem casselmanShalika_ramanujan_saturation
    (M : SphericalWhittakerModel n 𝒪 ϖ ψ q_half (fun _ ↦ (1 : ℂˣ)))
    {q : ℝ} (hq : 0 < q) (hsq : (q_half : ℂ) ^ 2 = (q : ℂ))
    {lam : Fin n → ℤ} (hlam : Antitone lam) : ‖M.W₀ (diagCoweight ϖ M.uniformizer_ne_zero lam)‖ =
      q ^ (-(DominantCoweightSchur.weylTwoRhoExponent lam : ℝ) / 2) *
        (TauCeti.weylDimension ⟨lam, hlam⟩ : ℝ) := by
  rw [casselmanShalika_formula M hlam, laurentSchur_eq_explicitRankComplex _ hlam, norm_mul,
    norm_algBorelHalfModulus_eq_rpow hq hsq lam]
  have hones : (fun _ : Fin n ↦ (((1 : ℂˣ) : ℂ))) = fun _ ↦ (1 : ℂ) := rfl
  rw [hones, laurentSchurComplex_eval_ones lam hlam,
    card_boundedSSYT_coweightBaseDiagram_eq_weylDimension lam hlam, Complex.norm_natCast]

/-- **General-Rank Luo–Rudnick–Sarnak $\theta$-Bound on Effective Dominant Coweights**. -/
theorem casselmanShalika_theta_bound {alpha : Fin n → ℂˣ}
    (M : SphericalWhittakerModel n 𝒪 ϖ ψ q_half alpha) {q theta : ℝ} (hq : 0 < q)
    (hsq : (q_half : ℂ) ^ 2 = (q : ℂ))
    (htheta : IsThetaBoundedSatake q theta (fun i ↦ (alpha i : ℂ)))
    {lam : Fin n → ℤ} (hlam : Antitone lam) (heff : DominantCoweightSchur.IsEffectiveCoweight lam) :
    ‖M.W₀ (diagCoweight ϖ M.uniformizer_ne_zero lam)‖ ≤
      q ^ (-(DominantCoweightSchur.weylTwoRhoExponent lam : ℝ) / 2 +
          theta * (DominantCoweightSchur.coweightSum lam : ℝ)) *
        (TauCeti.weylDimension ⟨lam, hlam⟩ : ℝ) := by
  let hdom : DominantCoweightSchur.IsDominantCoweight lam := hlam
  let μ := DominantCoweightSchur.effectiveDiagram lam hdom
  have hcard_z : (μ.card : ℤ) = DominantCoweightSchur.coweightSum lam := by
    have hc : μ.card = ∑ i : Fin n, (lam i - 0).toNat := YoungDiagram.card_ofRowLensFin _ _
    rw [hc, Nat.cast_sum, DominantCoweightSchur.coweightSum_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sub_zero]
    exact Int.toNat_of_nonneg (heff i)
  have hcard_r : (μ.card : ℝ) = (DominantCoweightSchur.coweightSum lam : ℝ) := by
    exact_mod_cast hcard_z
  have hwt : TauCeti.weightOfShape n μ = ⟨lam, hlam⟩ := by
    ext i
    rw [TauCeti.weightOfShape_apply, DominantCoweightSchur.rowLen_effectiveDiagram lam hdom i,
      Int.toNat_of_nonneg (heff i)]
  have hschur := norm_eval_diagramSchurPoly_le_of_isThetaBoundedSatake μ hq htheta
  rw [card_boundedSSYT_eq_weylDimension n μ
    (DominantCoweightSchur.colLen_zero_shiftedDiagram_le lam hdom 0), hwt, hcard_r] at hschur
  rw [casselmanShalika_formula M hlam,
    DominantCoweightSchur.laurentSchur_eq_eval_effectiveDiagram alpha hdom heff,
    norm_mul, norm_algBorelHalfModulus_eq_rpow hq hsq lam]
  calc q ^ (-(DominantCoweightSchur.weylTwoRhoExponent lam : ℝ) / 2) *
        ‖MvPolynomial.eval (fun i ↦ (alpha i : ℂ)) (TauCeti.diagramSchurPoly n ℂ μ)‖
      ≤ q ^ (-(DominantCoweightSchur.weylTwoRhoExponent lam : ℝ) / 2) *
          ((TauCeti.weylDimension ⟨lam, hlam⟩ : ℝ) *
            q ^ (theta * (DominantCoweightSchur.coweightSum lam : ℝ))) :=
        mul_le_mul_of_nonneg_left hschur (Real.rpow_pos_of_pos hq _).le
    _ = (q ^ (-(DominantCoweightSchur.weylTwoRhoExponent lam : ℝ) / 2) *
          q ^ (theta * (DominantCoweightSchur.coweightSum lam : ℝ))) *
          (TauCeti.weylDimension ⟨lam, hlam⟩ : ℝ) := by ring
    _ = q ^ (-(DominantCoweightSchur.weylTwoRhoExponent lam : ℝ) / 2 +
          theta * (DominantCoweightSchur.coweightSum lam : ℝ)) *
          (TauCeti.weylDimension ⟨lam, hlam⟩ : ℝ) := by rw [← Real.rpow_add hq]
end RamanujanBounds
end SymmetriesLowRankAndBounds
/-! ### 6. Concrete Arithmetic Witnesses Across Ranks $1, 2, 3$ and Primes $p = 2, 3$ -/
section ConcreteWitnesses
open ExplicitRankSpecializations
private lemma zpow_neg_two_primeHalfUnit (p : ℕ) (hp : Nat.Prime p) :
    (primeHalfUnit p hp : ℂ) ^ (-2 : ℤ) = (p : ℂ)⁻¹ := by
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, primeHalfUnit_sq p hp]

private lemma zpow_neg_four_primeHalfUnit (p : ℕ) (hp : Nat.Prime p) :
    (primeHalfUnit p hp : ℂ) ^ (-4 : ℤ) = ((p : ℂ) ^ 2)⁻¹ := by
  rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast,
    show (4 : ℕ) = 2 * 2 by rfl, pow_mul, primeHalfUnit_sq p hp]

private lemma gl2_ones_diag_eq {F : Type*} [Field F] {𝒪 : Subring F} {ϖ : F}
    {ψ : Multiplicative F →* ℂˣ} {q_half : ℂˣ} {alpha : Fin 2 → ℂˣ}
    (M : SphericalWhittakerModel 2 𝒪 ϖ ψ q_half alpha) :
    M.W₀ (diagCoweight ϖ M.uniformizer_ne_zero ![1, 1]) = (alpha 0 : ℂ) * (alpha 1 : ℂ) := by
  have hsh : (![1, 1] : Fin 2 → ℤ) = DominantCoweightSchur.shiftCoweight 1 0 := by
    ext i; fin_cases i <;> rfl
  rw [hsh, casselmanShalika_central_shift M 1 0, diagCoweight_zero, M.map_one, mul_one, zpow_one,
    Fin.prod_univ_two, Units.val_mul]

/-- **Concrete Rank-1 Dyadic Witness** on $\mathrm{GL}_1(\mathbb{Q})$ at $p = 2$, $\alpha = (3)$. -/
private theorem dyadic_gl1_witness :
    let alpha : Fin 1 → ℂˣ := ![Units.mk0 3 (by norm_num)]
    let M := dyadicWhittakerModel 1 alpha
    M.W₀ (diagCoweight (2 : ℚ) M.uniformizer_ne_zero ![3]) = 27 ∧
      M.W₀ (diagCoweight (2 : ℚ) M.uniformizer_ne_zero ![-2]) = (1 / 9 : ℂ) := by
  intro alpha M
  obtain ⟨h1, h1'⟩ := casselmanShalika_gl1 M 3
  obtain ⟨h2, h2'⟩ := casselmanShalika_gl1 M (-2)
  refine ⟨?_, ?_⟩
  · rw [h1, h1']
    change (3 : ℂ) ^ (3 : ℤ) = 27
    norm_num
  · rw [h2, h2']
    change (3 : ℂ) ^ (-2 : ℤ) = 1 / 9
    norm_num

/-- **Concrete Rank-2 Dyadic Witness** on $\mathrm{GL}_2(\mathbb{Q})$ at $p = 2$. -/
private theorem dyadic_gl2_witness :
    let alpha : Fin 2 → ℂˣ := ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)]
    let M := dyadicWhittakerModel 2 alpha
    M.W₀ (diagCoweight (2 : ℚ) M.uniformizer_ne_zero ![2, 0]) = (19 / 2 : ℂ) ∧
      M.W₀ (diagCoweight (2 : ℚ) M.uniformizer_ne_zero ![1, 1]) = 6 ∧
      M.W₀ (diagCoweight (2 : ℚ) M.uniformizer_ne_zero ![0, 1]) = 0 := by
  intro alpha M
  refine ⟨?_, ?_, ?_⟩
  · rw [casselmanShalika_gl2 M 2 0, gl2WhittakerValue_of_le _ _ _ (by omega : (0 : ℤ) ≤ 2)]
    change (primeHalfUnit 2 Nat.prime_two : ℂ) ^ (-(2 - 0 : ℤ)) * ((2 : ℂ) * 3) ^ (0 : ℤ) *
      ∑ k ∈ Finset.range 3, (2 : ℂ) ^ k * (3 : ℂ) ^ (2 - k) = 19 / 2
    rw [sub_zero, zpow_neg_two_primeHalfUnit 2 Nat.prime_two]
    simp [Finset.sum_range_succ]
    norm_num
  · rw [gl2_ones_diag_eq M]
    change (2 : ℂ) * 3 = 6
    norm_num
  · rw [casselmanShalika_gl2 M 0 1, gl2WhittakerValue_of_lt _ _ _ (by omega : (0 : ℤ) < 1)]

/-- **Concrete Rank-2 Triadic Tempered Witness** on $\mathrm{GL}_2(\mathbb{Q})$ at $p = 3$. -/
private theorem triadic_gl2_unitary_witness :
    let alpha : Fin 2 → ℂˣ := ![Units.mk0 Complex.I Complex.I_ne_zero,
      Units.mk0 (-Complex.I) (neg_ne_zero.mpr Complex.I_ne_zero)]
    let M := triadicWhittakerModel 2 alpha
    IsTemperedSatake (fun i ↦ (alpha i : ℂ)) ∧
      M.W₀ (diagCoweight (3 : ℚ) M.uniformizer_ne_zero ![1, 0]) = 0 ∧
      M.W₀ (diagCoweight (3 : ℚ) M.uniformizer_ne_zero ![2, 0]) = (-1 / 3 : ℂ) ∧
      M.W₀ (diagCoweight (3 : ℚ) M.uniformizer_ne_zero ![0, 1]) = 0 := by
  intro alpha M
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact Complex.norm_I
    · change ‖-Complex.I‖ = 1
      rw [norm_neg, Complex.norm_I]
  · rw [casselmanShalika_gl2 M 1 0, gl2WhittakerValue_of_le _ _ _ (by omega : (0 : ℤ) ≤ 1)]
    change _ * _ * ∑ k ∈ Finset.range 2, Complex.I ^ k * (-Complex.I) ^ (1 - k) = 0
    simp [Finset.sum_range_succ]
  · rw [casselmanShalika_gl2 M 2 0, gl2WhittakerValue_of_le _ _ _ (by omega : (0 : ℤ) ≤ 2)]
    change (primeHalfUnit 3 Nat.prime_three : ℂ) ^ (-(2 - 0 : ℤ)) *
      (Complex.I * -Complex.I) ^ (0 : ℤ) *
      ∑ k ∈ Finset.range 3, Complex.I ^ k * (-Complex.I) ^ (2 - k) = -1 / 3
    rw [sub_zero, zpow_neg_two_primeHalfUnit 3 Nat.prime_three]
    simp only [zpow_zero, mul_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hi : Complex.I ^ 0 * (-Complex.I) ^ (2 - 0) + Complex.I ^ 1 * (-Complex.I) ^ (2 - 1) +
        Complex.I ^ 2 * (-Complex.I) ^ (2 - 2) = -1 := by linear_combination Complex.I_sq
    rw [hi]
    norm_num
  · rw [casselmanShalika_gl2 M 0 1, gl2WhittakerValue_of_lt _ _ _ (by omega : (0 : ℤ) < 1)]

private theorem pAdic_gl3_adjoint_eval (p : ℕ) (hp : Nat.Prime p) :
    let alpha : Fin 3 → ℂˣ :=
      ![Units.mk0 1 one_ne_zero, Units.mk0 2 (by norm_num), Units.mk0 4 (by norm_num)]
    let M := pAdicRatWhittakerModel 3 p hp alpha
    M.W₀ (diagCoweight (p : ℚ) M.uniformizer_ne_zero ![2, 1, 0]) = ((p : ℂ) ^ 2)⁻¹ * 90 ∧
      M.W₀ (diagCoweight (p : ℚ) M.uniformizer_ne_zero ![1, 0, -1]) =
        (8 : ℂ)⁻¹ * (((p : ℂ) ^ 2)⁻¹ * 90) := by
  intro alpha M
  have h210 : M.W₀ (diagCoweight (p : ℚ) M.uniformizer_ne_zero ![2, 1, 0]) =
      ((p : ℂ) ^ 2)⁻¹ * 90 := by
    rw [casselmanShalika_gl3 M 2 1 0, gl3WhittakerValue_adjoint, zpow_neg_four_primeHalfUnit p hp]
    change ((p : ℂ) ^ 2)⁻¹ * (((1 : ℂ) + 2) * (1 + 4) * (2 + 4)) = ((p : ℂ) ^ 2)⁻¹ * 90
    ring
  refine ⟨h210, ?_⟩
  have hshift : (![1, 0, -1] : Fin 3 → ℤ) =
      DominantCoweightSchur.shiftCoweight (-1) ![2, 1, 0] := by
    ext i; fin_cases i <;> rfl
  rw [hshift, casselmanShalika_central_shift M (-1) ![2, 1, 0], h210, Fin.prod_univ_three,
    Units.val_zpow_eq_zpow_val]
  change ((1 : ℂ) * 2 * 4) ^ (-1 : ℤ) * (((p : ℂ) ^ 2)⁻¹ * 90) = _
  norm_num

/-- **Concrete Rank-3 Dyadic Adjoint Witness** on $\mathrm{GL}_3(\mathbb{Q})$ at $p = 2$. -/
private theorem dyadic_gl3_adjoint_witness :
    let alpha : Fin 3 → ℂˣ :=
      ![Units.mk0 1 one_ne_zero, Units.mk0 2 (by norm_num), Units.mk0 4 (by norm_num)]
    let M := dyadicWhittakerModel 3 alpha
    M.W₀ (diagCoweight (2 : ℚ) M.uniformizer_ne_zero ![2, 1, 0]) = (45 / 2 : ℂ) ∧
      M.W₀ (diagCoweight (2 : ℚ) M.uniformizer_ne_zero ![1, 0, -1]) = (45 / 16 : ℂ) := by
  intro alpha M
  obtain ⟨h1, h2⟩ := pAdic_gl3_adjoint_eval 2 Nat.prime_two
  exact ⟨h1.trans (by norm_num), h2.trans (by norm_num)⟩

/-- **Concrete Rank-3 Triadic Adjoint Witness** on $\mathrm{GL}_3(\mathbb{Q})$ at $p = 3$. -/
private theorem triadic_gl3_adjoint_witness :
    let alpha : Fin 3 → ℂˣ :=
      ![Units.mk0 1 one_ne_zero, Units.mk0 2 (by norm_num), Units.mk0 4 (by norm_num)]
    let M := triadicWhittakerModel 3 alpha
    M.W₀ (diagCoweight (3 : ℚ) M.uniformizer_ne_zero ![2, 1, 0]) = 10 ∧
      M.W₀ (diagCoweight (3 : ℚ) M.uniformizer_ne_zero ![1, 0, -1]) = (5 / 4 : ℂ) := by
  intro alpha M
  obtain ⟨h1, h2⟩ := pAdic_gl3_adjoint_eval 3 Nat.prime_three
  exact ⟨h1.trans (by norm_num), h2.trans (by norm_num)⟩

/-! ### 7. Multi-Hypothesis Sharpness Counterexamples -/

/-- **Sharpness Counterexample 1 (Non-Dominant Coweight Vanishing)** at `![0, 1]`. -/
theorem sharpness_nondominant_vanishing_dyadic_gl2 (alpha : Fin 2 → ℂˣ) :
    let M := dyadicWhittakerModel 2 alpha
    ¬ Antitone (![0, 1] : Fin 2 → ℤ) ∧ M.W₀ 1 = 1 ∧
      M.W₀ (diagCoweight (2 : ℚ) M.uniformizer_ne_zero ![0, 1]) = 0 := by
  intro M
  exact ⟨not_antitone_zero_one, M.map_one,
    M.diagCoweight_eq_zero_of_not_antitone not_antitone_zero_one⟩

/-- **Sharpness Counterexample 2 (Conductor Shift Breaking Dominant Vanishing)**. -/
theorem sharpness_ramified_conductor_shift :
    ¬ IsConductorZeroChar intSubringRat (2 : ℚ) ramifiedDoubleAddCharComplex ∧
      IsSphericalWhittaker intSubringRat ramifiedDoubleAddCharComplex ramifiedCosetWhittaker ∧
      ¬ Antitone (![0, 1] : Fin 2 → ℤ) ∧
      ramifiedCosetWhittaker (diagCoweight (2 : ℚ) two_ne_zero ![0, 1]) = 1 := by
  obtain ⟨_, hnot_cond, hsph, hval⟩ :=
    exists_sphericalWhittaker_ne_zero_non_dominant_of_ramifiedChar
  exact ⟨hnot_cond, hsph, not_antitone_zero_one, hval⟩

/-- **Sharpness Counterexample 3 (Necessity of Top Minuscule Hecke Operator $r = n$)**. -/
theorem sharpness_drop_top_minuscule_hecke_gl2 :
    let α₁ : Fin 2 → ℂˣ := ![Units.mk0 2 (by norm_num), Units.mk0 2 (by norm_num)]
    let α₂ : Fin 2 → ℂˣ := ![Units.mk0 1 one_ne_zero, Units.mk0 3 (by norm_num)]
    let q_half := primeHalfUnit 2 Nat.prime_two
    let M₁ := dyadicWhittakerModel 2 α₁
    let M₂ := dyadicWhittakerModel 2 α₂
    (∀ lam : Fin 2 → ℤ, Antitone lam →
      IwahoriWhittakerRecurrence.torusHeckeOp q_half 1 M₁.torusProfile lam =
        4 * M₁.torusProfile lam ∧
      IwahoriWhittakerRecurrence.torusHeckeOp q_half 1 M₂.torusProfile lam =
        4 * M₂.torusProfile lam) ∧
      M₁.W₀ (diagCoweight (2 : ℚ) M₁.uniformizer_ne_zero ![1, 1]) = 4 ∧
      M₂.W₀ (diagCoweight (2 : ℚ) M₂.uniformizer_ne_zero ![1, 1]) = 3 ∧ M₁.W₀ ≠ M₂.W₀ := by
  intro α₁ α₂ q_half M₁ M₂
  have hv₁ : M₁.W₀ (diagCoweight (2 : ℚ) M₁.uniformizer_ne_zero ![1, 1]) = 4 := by
    simpa [α₁] using (gl2_ones_diag_eq M₁).trans (by norm_num : (2 : ℂ) * 2 = 4)
  have hv₂ : M₂.W₀ (diagCoweight (2 : ℚ) M₂.uniformizer_ne_zero ![1, 1]) = 3 := by
    simpa [α₂] using (gl2_ones_diag_eq M₂).trans (by norm_num : (1 : ℂ) * 3 = 3)
  have heig : ∀ (α : Fin 2 → ℂˣ), (α 0 : ℂ) + (α 1 : ℂ) = 4 →
      ∀ (M : SphericalWhittakerModel 2 dyadicLocalSubring (2 : ℚ) dyadicAddChar q_half α)
        {lam : Fin 2 → ℤ}, Antitone lam →
        IwahoriWhittakerRecurrence.torusHeckeOp q_half 1 M.torusProfile lam =
          4 * M.torusProfile lam := fun α hsum M lam hlam ↦ by
    have hev : MvPolynomial.eval (fun i ↦ (α i : ℂ)) (MvPolynomial.esymm (Fin 2) ℂ 1) = 4 := by
      rw [MvPolynomial.esymm_one, map_sum, Fin.sum_univ_two, eval_X, eval_X, hsum]
    exact (M.heckeEigen 1 le_rfl (by omega) lam hlam).trans (by rw [hev, M.torusProfile_apply])
  have hs₁ : (α₁ 0 : ℂ) + (α₁ 1 : ℂ) = 4 := by
    change (2 : ℂ) + 2 = 4
    norm_num
  have hs₂ : (α₂ 0 : ℂ) + (α₂ 1 : ℂ) = 4 := by
    change (1 : ℂ) + 3 = 4
    norm_num
  refine ⟨fun lam hlam ↦ ⟨heig α₁ hs₁ M₁ hlam, heig α₂ hs₂ M₂ hlam⟩, hv₁, hv₂, fun heq ↦ ?_⟩
  have hpt : M₁.W₀ (diagCoweight (2 : ℚ) M₁.uniformizer_ne_zero ![1, 1]) =
      M₂.W₀ (diagCoweight (2 : ℚ) M₂.uniformizer_ne_zero ![1, 1]) :=
    congrFun heq (diagCoweight (2 : ℚ) M₁.uniformizer_ne_zero ![1, 1])
  rw [hv₁, hv₂] at hpt
  norm_num at hpt

/-- **Sharpness Counterexample 4 (Non-Tempered Satake Parameter Exceeding Ramanujan Bound)**. -/
theorem sharpness_nontempered_exceeds_ramanujan_bound :
    let hp5 : Nat.Prime 5 := Nat.prime_def_lt'.mpr ⟨by omega, fun m hm2 hm5 ⟨k, hk⟩ ↦ by
      rcases (by omega : m = 2 ∨ m = 3 ∨ m = 4) with rfl | rfl | rfl <;> omega⟩
    let q5 := primeHalfUnit 5 hp5
    let α5 : Fin 2 → ℂˣ := ![q5, q5⁻¹]
    let M5 := pAdicRatWhittakerModel 2 5 hp5 α5
    let hdom : Antitone (![2, 0] : Fin 2 → ℤ) := finTwo_antitone (by omega)
    ¬ IsTemperedSatake (fun i ↦ (α5 i : ℂ)) ∧
      M5.W₀ (diagCoweight (5 : ℚ) M5.uniformizer_ne_zero ![2, 0]) = (31 / 25 : ℂ) ∧
      (5 : ℝ) ^ (-(DominantCoweightSchur.weylTwoRhoExponent (![2, 0] : Fin 2 → ℤ) : ℝ) / 2) *
          (TauCeti.weylDimension ⟨![2, 0], hdom⟩ : ℝ) <
        ‖M5.W₀ (diagCoweight (5 : ℚ) M5.uniformizer_ne_zero ![2, 0])‖ := by
  intro hp5 q5 α5 M5 hdom
  have hval2 : gl2WhittakerValue (Real.sqrt 5 : ℂ) (Real.sqrt 5 : ℂ) ((Real.sqrt 5 : ℂ)⁻¹)
      2 0 = (31 / 25 : ℂ) := by
    have h2 := gl2WhittakerValue_steinberg_real_eq_sum (by norm_num : (0 : ℝ) < 5) 2
    norm_num [Finset.sum_range_succ] at h2
    exact h2
  have hlt2 : (3 / 5 : ℝ) < ‖gl2WhittakerValue (Real.sqrt 5 : ℂ) (Real.sqrt 5 : ℂ)
      ((Real.sqrt 5 : ℂ)⁻¹) 2 0‖ := by
    have h2r : (31 / 25 : ℂ) = ((31 / 25 : ℝ) : ℂ) := by push_cast; rfl
    rw [hval2, h2r, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 31 / 25)]
    norm_num
  have hM5_eq : M5.W₀ (diagCoweight (5 : ℚ) M5.uniformizer_ne_zero ![2, 0]) =
      gl2WhittakerValue (Real.sqrt 5 : ℂ) (Real.sqrt 5 : ℂ) ((Real.sqrt 5 : ℂ)⁻¹) 2 0 :=
    casselmanShalika_gl2 M5 2 0
  refine ⟨?_, hM5_eq.trans hval2, ?_⟩
  · intro htemp
    have h0 := htemp 0
    change ‖(Real.sqrt 5 : ℂ)‖ = 1 at h0
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 5)] at h0
    have hsq : Real.sqrt 5 ^ 2 = (1 : ℝ) ^ 2 := by rw [h0]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)] at hsq
    norm_num at hsq
  · have hrho : (DominantCoweightSchur.weylTwoRhoExponent (![2, 0] : Fin 2 → ℤ) : ℝ) = 2 := by
      rw [DominantCoweightSchur.weylTwoRhoExponent_fin_two]
      norm_num
    have hdim : TauCeti.weylDimension ⟨![2, 0], hdom⟩ = 3 := by
      rw [← card_boundedSSYT_coweightBaseDiagram_eq_weylDimension ![2, 0] hdom,
        coweightBaseDiagram_fin_two_eq_oneRowDiagram (by omega : (0 : ℤ) ≤ 2),
        show ((2 : ℤ) - 0).toNat = 2 from rfl]
      have hssyt :=
        TauCeti.eval_one_diagramSchurPoly_eq_card_boundedSSYT (R := ℕ) 2 (oneRowDiagram 2)
      rw [show (fun _ : Fin 2 ↦ (1 : ℕ)) = ![1, 1] by ext i; fin_cases i <;> rfl,
        eval_diagramSchurPoly_oneRowDiagram 1 1 2] at hssyt
      simpa [Finset.sum_range_succ] using hssyt.symm
    have hrhs : (5 : ℝ) ^ (-(2 : ℝ) / 2) * (3 : ℝ) = 3 / 5 := by
      rw [show -(2 : ℝ) / 2 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
      norm_num
    rw [hrho, hdim, Nat.cast_ofNat, hrhs, hM5_eq]
    exact hlt2

/-- **Sharpness Counterexample 5 (Necessity of Regularity and Non-Steinberg Normalizer)**. -/
theorem sharpness_root_collision_and_steinberg_weyl_sum :
    let M_sing := dyadicWhittakerModel 2 (fun _ ↦ (1 : ℂˣ))
    let β : Fin 2 → ℂˣ := ![Units.mk0 6 (by norm_num), Units.mk0 3 (by norm_num)]
    let M_st := dyadicWhittakerModel 2 β
    ¬ WeylBialternantSum.IsRegularSatake (![(1 : ℂ), 1] : Fin 2 → ℂ) ∧ M_sing.W₀ 1 = 1 ∧
      WeylBialternantSum.weylCharacterSum (![(1 : ℂ), 1] : Fin 2 → ℂ) 0 = 0 ∧
      WeylBialternantSum.csNormalizingFactor (1 / 2 : ℂ) (fun i ↦ (β i : ℂ)) = 0 ∧ M_st.W₀ 1 = 1 ∧
      WeylBialternantSum.csUnnormalizedWeylSum (1 / 2 : ℂ) (fun i ↦ (β i : ℂ)) 0 = 0 := by
  intro M_sing β M_st
  have hnot_inj : ¬ Function.Injective (![(1 : ℂ), 1] : Fin 2 → ℂ) :=
    fun hinj ↦ absurd (hinj rfl : (0 : Fin 2) = 1) Fin.zero_ne_one
  have h0_ones : ∀ i : Fin 2, (![(1 : ℂ), 1] : Fin 2 → ℂ) i ≠ 0 :=
    Fin.forall_fin_two.mpr ⟨one_ne_zero, one_ne_zero⟩
  have hst := WeylBialternantSum.csNormalizingFactor_eq_zero_of_steinberg (n := 2) le_rfl
    (qInv := (1 / 2 : ℂ)) (alpha := fun i ↦ (β i : ℂ)) (β 1).ne_zero
    (by
      change (1 / 2 : ℂ) * 6 = 3
      norm_num)
  exact ⟨fun hreg ↦ hnot_inj hreg.1, M_sing.map_one,
    WeylBialternantSum.weylCharacterSum_eq_zero_of_not_injective h0_ones hnot_inj 0,
    hst.1, M_st.map_one, hst.2 0⟩
end ConcreteWitnesses
end PaperLib.Automorphic.SchurWhittakerValue
