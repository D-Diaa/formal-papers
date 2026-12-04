module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.PolyhedronInvariant
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.PolyhedronTransform
import Mathlib.RingTheory.Filtration

/-!
# Axis Uniqueness and Canonical `δ`-Maximality

Axis uniqueness (`isAxisPrepared_of_isHironakaPrepared`, `span_curve_eq_of_isHironakaPrepared`)
and canonical `δ`-maximality (`weightedIdeal_eq_of_same_z`, `weightedInitialForm_eq_of_sub_mem_gt`,
`taylorCoeff_zpow_ne_zero_of_one_lt_deltaInv`, `deltaInv_le_of_not_diagSolvable`) for
Hironaka-prepared regular systems of parameters `(u, v, z)` in a 3-dimensional regular local ring.
-/
universe u
namespace AlgebraicGeometry
open IsLocalRing MvPolynomial
public section
section AxisAndDeltaMaximality
variable {S : Type u} [CommRing S]

/-- Every Hironaka-prepared regular system of parameters is automatically axis-prepared. -/
theorem isAxisPrepared_of_isHironakaPrepared [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {f : S} {m : ℕ} (hprep : IsHironakaPrepared hdim hspan f m) :
    IsAxisPrepared hdim hspan f m := by
  intro hA b hb hB r
  have hspan' : Ideal.span {u, v, z + r * v ^ b} = maximalIdeal S := by
    have := span_param_change_z (u := u) (v := v) (z := z) (r := r) (a := 0) (b := b) (by omega)
    simpa using this.trans hspan
  by_contra hnone
  have hnone' : ∀ p ∈ polyhedronPoints hdim hspan' f m, p.1 = 0 → (b : ℚ) < p.2 := by
    intro p hp hp1; by_contra hle; exact hnone ⟨p, hp, hp1, not_lt.mp hle⟩
  have hb_pos : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr (by omega)
  have hβ_pos : (0 : ℚ) < (b : ℚ)⁻¹ := inv_pos.mpr hb_pos
  let α : ℚ := (m.factorial : ℚ) + 1
  have hα_pos : 0 < α := by positivity
  have hwt : (0 : ℚ) * α + (b : ℚ) * (b : ℚ)⁻¹ = 1 := by
    rw [zero_mul, zero_add, mul_inv_cancel₀ hb_pos.ne']
  have hne : (polyhedronPoints hdim hspan f m).Nonempty := Set.nonempty_iff_ne_empty.mpr fun he ↦
    WithTop.coe_ne_top (hA.symm.trans ((leftmostA_eq_top_iff hdim hspan f m).mpr he))
  have hpt0 : ((0 : ℚ), (b : ℚ)) ∈ polyhedronPoints hdim hspan f m := by
    obtain ⟨a₀, b₀, _, _, hA0, hB0, hmem0, _, _⟩ := exists_leftmostVertex hdim hspan f m hne
    have ha : a₀ = 0 := WithTop.coe_eq_coe.mp (hA0.symm.trans hA)
    have hb' : b₀ = (b : ℚ) := WithTop.coe_eq_coe.mp (hB0.symm.trans hB)
    rwa [← ha, ← hb']
  have hf'_gt : ∀ s : Fin 3 →₀ ℕ, s 2 < m → taylorCoeff hdim hspan' f s ≠ 0 →
      (m : ℚ) < monomialWeight α (b : ℚ)⁻¹ s := by
    intro s hs hcs
    rw [monomialWeight_gt_iff_projPoint hs]
    have hpm : projPoint m s ∈ polyhedronPoints hdim hspan' f m := ⟨s, hs, hcs, rfl⟩
    have hp0 := (polyhedronPoints_subset_newtonPolyhedron hdim hspan' f m hpm).1
    have hp1 := (polyhedronPoints_subset_newtonPolyhedron hdim hspan' f m hpm).2.1
    by_cases h0 : (projPoint m s).1 = 0
    · have hgt := hnone' _ hpm h0
      rw [h0, zero_mul, zero_add, ← div_eq_mul_inv, one_lt_div hb_pos]; exact hgt
    · have hpos : 0 < (projPoint m s).1 := lt_of_le_of_ne hp0 (Ne.symm h0)
      have hge1 : 1 ≤ (projPoint m s).1 * (m.factorial : ℚ) := by
        rw [projPoint_fst_eq]
        have hs0_pos : 0 < s 0 := by
          by_contra h0'; push Not at h0'; have hs0 : s 0 = 0 := by omega
          rw [projPoint_fst_eq, hs0, Nat.cast_zero, zero_div] at hpos; exact lt_irrefl 0 hpos
        obtain ⟨q_fac, hq_fac⟩ :=
          Nat.dvd_factorial (by omega : 0 < m - s 2) (by omega : m - s 2 ≤ m)
        have hden_pos : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs)
        have hsub : (m : ℚ) - (s 2 : ℚ) = ((m - s 2 : ℕ) : ℚ) := (Nat.cast_sub hs.le).symm
        have hq_pos : 1 ≤ q_fac := by
          by_contra h0'; push Not at h0'; have hq0 : q_fac = 0 := by omega
          rw [hq0, mul_zero] at hq_fac; exact (Nat.factorial_pos m).ne' hq_fac
        rw [hsub, div_mul_eq_mul_div, one_le_div (by rw [← hsub]; exact hden_pos), hq_fac,
          Nat.cast_mul, mul_comm ((m - s 2 : ℕ) : ℚ)]
        have : (1 : ℚ) ≤ (s 0 : ℚ) * (q_fac : ℚ) := by
          have h1 : (1 : ℚ) ≤ (s 0 : ℚ) := by exact_mod_cast hs0_pos
          have h2 : (1 : ℚ) ≤ (q_fac : ℚ) := by exact_mod_cast hq_pos
          nlinarith
        nlinarith [show (0 : ℚ) < ((m - s 2 : ℕ) : ℚ) from by rw [← hsub]; exact hden_pos]
      have h2 : 0 ≤ (projPoint m s).2 * (b : ℚ)⁻¹ := mul_nonneg hp1 hβ_pos.le
      dsimp only [α]; nlinarith
  have hf'_mem : f ∈ weightedIdeal u v (z + r * v ^ b) α (b : ℚ)⁻¹ m := by
    rw [mem_weightedIdeal_iff_taylorCoeff hdim hspan' hα_pos hβ_pos (m : ℚ) f]
    intro s hcs
    by_cases hs : s 2 < m
    · exact (hf'_gt s hs hcs).le
    · rw [monomialWeight_def]
      have h0 : 0 ≤ (s 0 : ℚ) * α := mul_nonneg (Nat.cast_nonneg _) hα_pos.le
      have h1 : 0 ≤ (s 1 : ℚ) * (b : ℚ)⁻¹ := mul_nonneg (Nat.cast_nonneg _) hβ_pos.le
      have h2 : (m : ℚ) ≤ (s 2 : ℚ) := Nat.cast_le.mpr (not_lt.mp hs)
      linarith
  have hzeq : z + r * u ^ 0 * v ^ b = z + r * v ^ b := by ring
  have hf_mem : f ∈ weightedIdeal u v z α (b : ℚ)⁻¹ m := by
    have heq := weightedIdeal_param_change_z (u := u) (v := v) (z := z) (r := r) (q := (m : ℚ)) hwt
    rw [hzeq] at heq; exact heq ▸ hf'_mem
  have hwin' : weightedInitialForm hdim hspan' hα_pos hβ_pos m hf'_mem =
      C (taylorCoeff hdim hspan' f (Finsupp.single 2 m)) * X 2 ^ m := by
    ext s; rw [coeff_weightedInitialForm]
    have hmon : (C (taylorCoeff hdim hspan' f (Finsupp.single 2 m)) *
        (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m).coeff s =
        if Finsupp.single 2 m = s then taylorCoeff hdim hspan' f (Finsupp.single 2 m) else 0 := by
      rw [show C (taylorCoeff hdim hspan' f (Finsupp.single 2 m)) *
          (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m =
          monomial (Finsupp.single 2 m) (taylorCoeff hdim hspan' f (Finsupp.single 2 m)) by
        rw [monomial_eq]; simp, coeff_monomial]
    rw [hmon]
    split_ifs with hw hse hse
    · subst hse; rfl
    · by_cases hs : s 2 < m
      · by_contra hne0; exact absurd hw (hf'_gt s hs hne0).ne'
      · exfalso; apply hse; ext i; fin_cases i
        · by_contra h0; push Not at h0
          have hs0 : (0 : ℚ) < (s 0 : ℚ) :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by simpa using Ne.symm h0))
          rw [monomialWeight_def] at hw
          have : 0 ≤ (s 1 : ℚ) * (b : ℚ)⁻¹ := mul_nonneg (Nat.cast_nonneg _) hβ_pos.le
          have : (m : ℚ) ≤ (s 2 : ℚ) := Nat.cast_le.mpr (not_lt.mp hs)
          nlinarith
        · by_contra h1; push Not at h1
          have hs1 : (0 : ℚ) < (s 1 : ℚ) :=
            Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by simpa using Ne.symm h1))
          rw [monomialWeight_def] at hw
          have : 0 ≤ (s 0 : ℚ) * α := mul_nonneg (Nat.cast_nonneg _) hα_pos.le
          have : (m : ℚ) ≤ (s 2 : ℚ) := Nat.cast_le.mpr (not_lt.mp hs)
          nlinarith
        · have : s 2 = m := by
            by_contra h2; have hgt : m < s 2 := lt_of_le_of_ne (not_lt.mp hs) (Ne.symm h2)
            rw [monomialWeight_def] at hw
            have : 0 ≤ (s 0 : ℚ) * α := mul_nonneg (Nat.cast_nonneg _) hα_pos.le
            have : 0 ≤ (s 1 : ℚ) * (b : ℚ)⁻¹ := mul_nonneg (Nat.cast_nonneg _) hβ_pos.le
            have : (m : ℚ) < (s 2 : ℚ) := Nat.cast_lt.mpr hgt
            linarith
          simpa using this.symm
    · subst hse; exfalso; apply hw; rw [monomialWeight_def]; simp
    · rfl
  have hshift := weightedInitialForm_param_change_z hdim hspan hα_pos hβ_pos (a := 0) (b := b)
    (by omega) hwt m hf_mem (r := r)
  have hwin_eq : weightedInitialForm hdim hspan' hα_pos hβ_pos m hf'_mem =
      aeval ![X 0, X 1, X 2 - C (residue S r) * X 0 ^ 0 * X 1 ^ b]
        (weightedInitialForm hdim hspan hα_pos hβ_pos m hf_mem) := by
    have hcast : ∀ {z₁ z₂ : S} (hz : z₁ = z₂) (h1 : Ideal.span {u, v, z₁} = maximalIdeal S)
        (h2 : Ideal.span {u, v, z₂} = maximalIdeal S)
        (hf1 : f ∈ weightedIdeal u v z₁ α (b : ℚ)⁻¹ m)
        (hf2 : f ∈ weightedIdeal u v z₂ α (b : ℚ)⁻¹ m),
        weightedInitialForm hdim h1 hα_pos hβ_pos m hf1 =
          weightedInitialForm hdim h2 hα_pos hβ_pos m hf2 := by
      intro _ _ hz; subst hz; intro _ _ _ _; rfl
    exact (hcast hzeq.symm hspan' _ hf'_mem _).trans hshift
  let c := taylorCoeff hdim hspan' f (Finsupp.single 2 m)
  have hwin_orig : weightedInitialForm hdim hspan hα_pos hβ_pos m hf_mem =
      C c * (X 2 + C (residue S r) * X 0 ^ 0 * X 1 ^ b) ^ m := by
    have hinv_eq : aeval ![X 0, X 1, X 2 + C (residue S r) * X 0 ^ 0 * X 1 ^ b]
        (aeval ![X 0, X 1, X 2 - C (residue S r) * X 0 ^ 0 * X 1 ^ b]
          (weightedInitialForm hdim hspan hα_pos hβ_pos m hf_mem)) =
        weightedInitialForm hdim hspan hα_pos hβ_pos m hf_mem := by
      rw [← AlgHom.comp_apply]
      have hcomp : (aeval ![X 0, X 1, X 2 + C (residue S r) * X 0 ^ 0 * X 1 ^ b]).comp
          (aeval ![X 0, X 1, X 2 - C (residue S r) * X 0 ^ 0 * X 1 ^ b]) = AlgHom.id _ _ := by
        apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp
      rw [hcomp, AlgHom.id_apply]
    rw [← hinv_eq, ← hwin_eq, hwin']
    simp [c, map_mul, map_pow, algebraMap_eq]
  obtain ⟨s0, hs0_lt, hs0_ne, hs0_proj⟩ := hpt0
  have hs0_w : monomialWeight α (b : ℚ)⁻¹ s0 = (m : ℚ) := by
    have h1 := congrArg Prod.fst hs0_proj
    have h2 := congrArg Prod.snd hs0_proj
    rw [projPoint_fst_eq] at h1; rw [projPoint_snd_eq] at h2
    have hden : (0 : ℚ) < (m : ℚ) - (s0 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs0_lt)
    have h0' : (s0 0 : ℚ) = 0 := by
      have := (div_eq_iff hden.ne').mp h1.symm; linarith
    have h1' : (s0 1 : ℚ) = (b : ℚ) * ((m : ℚ) - (s0 2 : ℚ)) := (div_eq_iff hden.ne').mp h2.symm
    rw [monomialWeight_def, h0', zero_mul, zero_add, h1', mul_assoc, mul_comm ((m : ℚ) - _),
      ← mul_assoc, mul_inv_cancel₀ hb_pos.ne', one_mul]; ring
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    have hcoeff := congrArg (fun p ↦ p.coeff s0) hwin_orig
    rw [hc0, map_zero, zero_mul, coeff_weightedInitialForm] at hcoeff
    simp only [hs0_w, ↓reduceIte, AddMonoidAlgebra.coeff_zero] at hcoeff
    exact hs0_ne hcoeff
  have hr_ne : residue S r ≠ 0 := fun hr0 ↦ by
    have hcoeff := congrArg (fun p ↦ p.coeff s0) hwin_orig
    rw [hr0, map_zero, zero_mul, zero_mul, add_zero, coeff_weightedInitialForm] at hcoeff
    simp only [hs0_w, ↓reduceIte] at hcoeff
    have hmon0 : (C c * (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m).coeff s0 = 0 := by
      have hne_s : Finsupp.single (2 : Fin 3) m ≠ s0 := fun heq ↦ by
        have := congrArg (fun t : Fin 3 →₀ ℕ ↦ t 2) heq; simp at this; omega
      rw [show C c * (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m =
          monomial (Finsupp.single 2 m) c by rw [monomial_eq]; simp,
        coeff_monomial]; simp [hne_s]
    exact hs0_ne (hcoeff.trans hmon0)
  exact hprep.2 0 b (by omega) ⟨α, (b : ℚ)⁻¹, hα_pos, hβ_pos, hwt, hf_mem, c, residue S r,
    hc_ne, hr_ne, hwin_orig⟩

private lemma mem_span_triple_iff {u v z x : S} :
    x ∈ Ideal.span ({u, v, z} : Set S) ↔ ∃ a b c : S, a * u + b * v + c * z = x := by
  rw [Ideal.mem_span_insert]
  constructor
  · rintro ⟨a, y, hy, rfl⟩
    rw [Ideal.mem_span_pair] at hy
    obtain ⟨b, c, rfl⟩ := hy
    exact ⟨a, b, c, by ring⟩
  · rintro ⟨a, b, c, rfl⟩
    exact ⟨a, b * v + c * z, Ideal.mem_span_pair.mpr ⟨b, c, rfl⟩, by ring⟩

/-- Helper: if `z1 ∈ ⟨u, v⟩ ⊔ 𝔪 * ⟨z⟩` and `f ∈ ⟨u, z1⟩^m` (`1 ≤ m`), then
`taylorCoeff f (0, 0, m) = 0`. -/
private lemma taylorCoeff_zpow_eq_zero_of_mem_curve_nonunit [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z z1 f : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {m : ℕ} (hm : 1 ≤ m) (hf : f ∈ Ideal.span ({u, z1} : Set S) ^ m)
    (hz1 : z1 ∈ Ideal.span ({u, v} : Set S) ⊔ maximalIdeal S * Ideal.span {z}) :
    taylorCoeff hdim hspan f (Finsupp.single 2 m) = 0 := by
  let α : ℚ := (m : ℚ) + 1
  have hα : 0 < α := by positivity
  have hm_q : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hu_gt : u ∈ weightedIdealGT u v z α α 1 := by
    simpa [α] using monomial_mem_weightedIdealGT u v z (α := α) (β := α) (r := 1)
      (i := 1) (j := 0) (l := 0) (by dsimp only [α]; push_cast; linarith)
  have hv_gt : v ∈ weightedIdealGT u v z α α 1 := by
    simpa [α] using monomial_mem_weightedIdealGT u v z (α := α) (β := α) (r := 1)
      (i := 0) (j := 1) (l := 0) (by dsimp only [α]; push_cast; linarith)
  have hmz_gt : maximalIdeal S * Ideal.span {z} ≤ weightedIdealGT u v z α α 1 := by
    rw [← hspan, Ideal.mul_le]; intro a ha b hb
    rw [Ideal.mem_span_singleton] at hb; obtain ⟨c, rfl⟩ := hb
    have ha_w : a ∈ weightedIdeal u v z α α 1 := by
      have hle : Ideal.span ({u, v, z} : Set S) ≤ weightedIdeal u v z α α 1 := by
        rw [Ideal.span_le]; rintro w (hw | hw | hw)
        · rw [hw]; exact weightedIdealGT_le_weightedIdeal _ _ _ _ _ _ hu_gt
        · rw [hw]; exact weightedIdealGT_le_weightedIdeal _ _ _ _ _ _ hv_gt
        · rw [hw]; simpa using monomial_mem_weightedIdeal u v z (α := α) (β := α) (r := 1)
            (i := 0) (j := 0) (l := 1) (by simp)
      exact hle ha
    have hz_gt : z ∈ weightedIdeal u v z α α 1 := by
      simpa using monomial_mem_weightedIdeal u v z (α := α) (β := α) (r := 1)
        (i := 0) (j := 0) (l := 1) (by simp)
    have hmul : a * z ∈ weightedIdeal u v z α α 2 := by
      have := weightedIdeal_mul_le u v z α α 1 1 (Ideal.mul_mem_mul ha_w hz_gt)
      norm_num at this; exact this
    have h2_gt : weightedIdeal u v z α α 2 ≤ weightedIdealGT u v z α α 1 := by
      refine Ideal.span_le.mpr ?_; rintro _ ⟨i, j, l, hge, rfl⟩
      exact monomial_mem_weightedIdealGT u v z (by linarith)
    rw [show a * (z * c) = c * (a * z) by ring]
    exact Ideal.mul_mem_left _ c (h2_gt hmul)
  have hz1_gt : z1 ∈ weightedIdealGT u v z α α 1 := by
    have hle : Ideal.span ({u, v} : Set S) ⊔ maximalIdeal S * Ideal.span {z} ≤
        weightedIdealGT u v z α α 1 :=
      sup_le (Ideal.span_le.mpr (by rintro w (rfl | rfl); exacts [hu_gt, hv_gt])) hmz_gt
    exact hle hz1
  have hpow_gt : ∀ k : ℕ, 1 ≤ k → Ideal.span ({u, z1} : Set S) ^ k ≤
      weightedIdealGT u v z α α (k : ℚ) := fun k hk ↦ by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0; rw [pow_one, Nat.cast_one, Ideal.span_le]
        rintro w (rfl | rfl); exacts [hu_gt, hz1_gt]
      · rw [pow_succ, Nat.cast_succ, Ideal.mul_le]; intro a ha b hb
        have ha' := ih (by omega) ha
        have hb' : b ∈ weightedIdealGT u v z α α 1 :=
          Ideal.span_le.mpr (by rintro w (rfl | rfl); exacts [hu_gt, hz1_gt]) hb
        exact weightedIdeal_mul_weightedIdealGT_le u v z α α (k : ℚ) 1
          (Ideal.mul_mem_mul (weightedIdealGT_le_weightedIdeal _ _ _ _ _ _ ha') hb')
  have hf_gt : f ∈ weightedIdealGT u v z α α m := hpow_gt m hm hf
  by_contra hne
  have hlt := (mem_weightedIdealGT_iff_taylorCoeff hdim hspan hα hα (m : ℚ) f).mp hf_gt
    (Finsupp.single 2 m) hne
  rw [monomialWeight_def] at hlt; simp at hlt

/-- **Axis Uniqueness Theorem**: if `(u, v, z)` is Hironaka-prepared for `(f, m)` (`1 ≤ m`) and
`f` is `z`-regular of order `m` (`taylorCoeff f (0, 0, m) ≠ 0`), then any regular equimultiple
curve `⟨u, z1⟩` containing `u` (`f ∈ ⟨u, z1⟩^m`, `z1 ∈ 𝔪`) coincides with `⟨u, z⟩`. -/
theorem span_curve_eq_of_isHironakaPrepared [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z z1 f : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {m : ℕ} (hm : 1 ≤ m) (hprep : IsHironakaPrepared hdim hspan f m)
    (hreg : taylorCoeff hdim hspan f (Finsupp.single 2 m) ≠ 0)
    (hz1_mem : z1 ∈ maximalIdeal S) (hf : f ∈ Ideal.span ({u, z1} : Set S) ^ m) :
    Ideal.span ({u, z1} : Set S) = Ideal.span ({u, z} : Set S) := by
  classical
  have hm_q : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  have hz1_in : z1 ∈ Ideal.span ({u, z} : Set S) := by
    by_contra hnot
    let I : Ideal S := Ideal.span ({u, z} : Set S)
    have hI_le : I ≤ maximalIdeal S :=
      Ideal.span_le.mpr (by rintro w (rfl | rfl) <;> exact hspan ▸ Ideal.subset_span (by simp))
    have hI_ne : I ≠ ⊤ := fun htop ↦ (IsLocalRing.maximalIdeal.isMaximal S).ne_top
      (top_le_iff.mp (htop ▸ hI_le))
    let _ : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI_ne
    let _ : IsLocalRing (S ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I)
      Ideal.Quotient.mk_surjective
    have hmaxQ : maximalIdeal (S ⧸ I) = Ideal.span {Ideal.Quotient.mk I v} := by
      apply le_antisymm
      · intro x hx
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hs : s ∈ maximalIdeal S := by
          by_contra hnu
          exact (mem_maximalIdeal _).mp hx (IsUnit.map (Ideal.Quotient.mk I)
            (notMem_maximalIdeal.mp hnu))
        rw [← hspan, mem_span_triple_iff] at hs
        obtain ⟨c1, c2, c3, rfl⟩ := hs
        have h1 : Ideal.Quotient.mk I (c1 * u + c3 * z) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (add_mem
            (Ideal.mul_mem_left _ c1 (Ideal.subset_span (by simp)))
            (Ideal.mul_mem_left _ c3 (Ideal.subset_span (by simp))))
        rw [show c1 * u + c2 * v + c3 * z = c2 * v + (c1 * u + c3 * z) by ring, map_add, h1,
          add_zero, map_mul]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      · rw [Ideal.span_singleton_le_iff_mem]
        exact (mem_maximalIdeal _).mpr fun hu ↦ by
          obtain ⟨w, hw⟩ := hu.exists_right_inv
          obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective w
          have hsub : v * s - 1 ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp (by
            rw [map_sub, map_mul, map_one, hw, sub_self])
          have h1 : (1 : S) ∈ maximalIdeal S := by
            have hv : v ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
            have := sub_mem (Ideal.mul_mem_right s _ hv) (hI_le hsub)
            simp at this
          exact (IsLocalRing.maximalIdeal.isMaximal S).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
    have hkrull := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (S ⧸ I))
      (IsLocalRing.maximalIdeal.isMaximal _).ne_top
    have hne0 : Ideal.Quotient.mk I z1 ≠ 0 := fun h0 ↦ hnot (Ideal.Quotient.eq_zero_iff_mem.mp h0)
    have hex_k : ∃ k : ℕ, z1 ∉ I ⊔ Ideal.span {v ^ k} := by
      by_contra hall; push Not at hall
      have hmem_inf : Ideal.Quotient.mk I z1 ∈ ⨅ k : ℕ, maximalIdeal (S ⧸ I) ^ k := by
        rw [Ideal.mem_iInf]; intro k
        rw [hmaxQ, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hall k)
        rw [Ideal.mem_span_singleton] at hb; obtain ⟨c, rfl⟩ := hb
        refine ⟨Ideal.Quotient.mk I c, ?_⟩
        rw [← hab, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add, map_mul, map_pow]
      rw [hkrull, Ideal.mem_bot] at hmem_inf; exact hne0 hmem_inf
    let k0 := Nat.find hex_k
    have hk0_spec : z1 ∉ I ⊔ Ideal.span {v ^ k0} := Nat.find_spec hex_k
    have hk0_ge2 : 2 ≤ k0 := by
      by_contra hlt; push Not at hlt
      interval_cases k0
      · apply hk0_spec; rw [pow_zero, Ideal.span_singleton_one, sup_top_eq]; trivial
      · apply hk0_spec; rw [pow_one]
        have heq : I ⊔ Ideal.span {v} = maximalIdeal S := by
          rw [← hspan]; dsimp only [I]; rw [← Ideal.span_union]
          congr 1; ext x; simp [or_left_comm]
        rwa [heq]
    let b : ℕ := k0 - 1
    have hb_pos : 1 ≤ b := by omega
    have hz1_in_b : z1 ∈ I ⊔ Ideal.span {v ^ b} := by
      by_contra hnot_b; exact Nat.find_min hex_k (by omega : b < k0) hnot_b
    obtain ⟨a, ha, b_el, hb_el, hab_eq⟩ := Submodule.mem_sup.mp hz1_in_b
    rw [Ideal.mem_span_pair] at ha; obtain ⟨a_u, a_z, rfl⟩ := ha
    rw [Ideal.mem_span_singleton] at hb_el; obtain ⟨r, rfl⟩ := hb_el
    have hr_unit : IsUnit r := by
      by_contra hnu
      have hr_m : r ∈ maximalIdeal S := (mem_maximalIdeal _).mpr hnu
      rw [← hspan, mem_span_triple_iff] at hr_m
      obtain ⟨c1, c2, c3, rfl⟩ := hr_m
      apply hk0_spec
      rw [← hab_eq, show k0 = b + 1 by omega]
      have hrewrite : a_u * u + a_z * z + v ^ b * (c1 * u + c2 * v + c3 * z) =
          ((a_u + v ^ b * c1) * u + (a_z + v ^ b * c3) * z) + c2 * v ^ (b + 1) := by
        rw [pow_succ]; ring
      rw [hrewrite]
      exact Submodule.add_mem_sup (add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
        (Ideal.mul_mem_left _ c2 (Ideal.subset_span rfl))
    have haz_unit : IsUnit a_z := by
      by_contra hnu
      have haz_m : a_z ∈ maximalIdeal S := (mem_maximalIdeal _).mpr hnu
      have hz1_bad : z1 ∈ Ideal.span ({u, v} : Set S) ⊔ maximalIdeal S * Ideal.span {z} := by
        rw [← hab_eq, show a_u * u + a_z * z + v ^ b * r =
            (a_u * u + (v ^ (b - 1) * r) * v) + a_z * z by
              have hvb : v ^ b = v ^ (b - 1) * v := by
                rw [← pow_succ, Nat.sub_add_cancel hb_pos]
              rw [hvb]; ring]
        exact Submodule.add_mem_sup
          (add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
            (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))))
          (Ideal.mul_mem_mul haz_m (Ideal.subset_span rfl))
      exact hreg (taylorCoeff_zpow_eq_zero_of_mem_curve_nonunit hdim hspan hm hf hz1_bad)
    obtain ⟨uz, huz⟩ := haz_unit
    let invz : S := ↑uz⁻¹
    have hinvz : invz * a_z = 1 := by simp [invz, ← huz]
    let w : S := invz * z1
    have hw_eq : w = (z + (invz * r) * v ^ b) + (invz * a_u) * u := by
      dsimp only [w]; rw [← hab_eq]; linear_combination z * hinvz
    have hspan_uw : Ideal.span ({u, z1} : Set S) = Ideal.span ({u, w} : Set S) := by
      apply le_antisymm <;> rw [Ideal.span_le]
      · rintro x (rfl | rfl)
        · exact Ideal.subset_span (by simp)
        · rw [show x = a_z * w by dsimp only [w]; linear_combination -x * hinvz]
          exact Ideal.mul_mem_left _ a_z (Ideal.subset_span (by simp))
      · rintro x (rfl | rfl)
        · exact Ideal.subset_span (by simp)
        · exact Ideal.mul_mem_left _ invz (Ideal.subset_span (by simp))
    let α : ℚ := (m : ℚ) + 1
    let β : ℚ := (b : ℚ)⁻¹
    have hα : 0 < α := by positivity
    have hb_q : (0 : ℚ) < (b : ℚ) := Nat.cast_pos.mpr (by omega)
    have hβ : 0 < β := inv_pos.mpr hb_q
    have hwt : (0 : ℚ) * α + (b : ℚ) * β = 1 := by
      dsimp only [β]; rw [zero_mul, zero_add, mul_inv_cancel₀ hb_q.ne']
    have hu_gt : u ∈ weightedIdealGT u v z α β 1 := by
      simpa [α] using monomial_mem_weightedIdealGT u v z (α := α) (β := β) (r := 1)
        (i := 1) (j := 0) (l := 0) (by dsimp only [α]; push_cast; linarith)
    have hvb_w : v ^ b ∈ weightedIdeal u v z α β 1 := by
      simpa using monomial_mem_weightedIdeal u v z (α := α) (β := β) (r := 1)
        (i := 0) (j := b) (l := 0) (by
          dsimp only [β]; rw [Nat.cast_zero, zero_mul, zero_add, add_zero,
            mul_inv_cancel₀ hb_q.ne'])
    have hz_m : z ∈ weightedIdeal u v z α β 1 := by
      simpa using monomial_mem_weightedIdeal u v z (α := α) (β := β) (r := 1)
        (i := 0) (j := 0) (l := 1) (by simp)
    have hw_w : w ∈ weightedIdeal u v z α β 1 := by
      rw [hw_eq]
      exact add_mem (add_mem hz_m (Ideal.mul_mem_left _ (invz * r) hvb_w))
        (Ideal.mul_mem_left _ _ (weightedIdealGT_le_weightedIdeal _ _ _ _ _ _ hu_gt))
    have hf_uw : f ∈ Ideal.span ({u, w} : Set S) ^ m := hspan_uw ▸ hf
    have hpow_w (x₀ : S) (hx₀ : x₀ ∈ weightedIdeal u v z α β 1) (t : ℕ) :
        x₀ ^ t ∈ weightedIdeal u v z α β (t : ℚ) := by
      induction t with
      | zero =>
        simp only [CharP.cast_eq_zero, pow_zero]
        exact Ideal.subset_span ⟨0, 0, 0, by simp, by simp⟩
      | succ t ih =>
        rw [pow_succ, Nat.cast_succ]
        exact weightedIdeal_mul_le u v z α β (t : ℚ) 1 (Ideal.mul_mem_mul ih hx₀)
    have hpow_decomp : ∀ k : ℕ, 1 ≤ k → ∀ x ∈ Ideal.span ({u, w} : Set S) ^ k,
        ∃ g : S, x - g * w ^ k ∈ weightedIdealGT u v z α β (k : ℚ) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; intro x hx; rw [pow_one, Ideal.mem_span_pair] at hx
          obtain ⟨c1, c2, rfl⟩ := hx
          refine ⟨c2, ?_⟩
          rw [pow_one, show c1 * u + c2 * w - c2 * w = c1 * u by ring]
          exact Ideal.mul_mem_left _ c1 hu_gt
        · intro x hx
          rw [pow_succ] at hx
          refine Submodule.mul_induction_on hx ?_ ?_
          · intro p hp q hq
            obtain ⟨gp, hgp⟩ := ih (by omega) p hp
            rw [Ideal.mem_span_pair] at hq; obtain ⟨c1, c2, rfl⟩ := hq
            refine ⟨gp * c2, ?_⟩
            have hq_w : c1 * u + c2 * w ∈ weightedIdeal u v z α β 1 :=
              add_mem (Ideal.mul_mem_left _ c1 (weightedIdealGT_le_weightedIdeal _ _ _ _ _ _ hu_gt))
                (Ideal.mul_mem_left _ c2 hw_w)
            have h1 : (p - gp * w ^ k) * (c1 * u + c2 * w) ∈
                weightedIdealGT u v z α β ((k : ℚ) + 1) := by
              rw [mul_comm, add_comm (k : ℚ) 1]
              exact weightedIdeal_mul_weightedIdealGT_le u v z α β 1 (k : ℚ)
                (Ideal.mul_mem_mul hq_w hgp)
            have h2 := weightedIdeal_mul_weightedIdealGT_le u v z α β (k : ℚ) 1
              (Ideal.mul_mem_mul (Ideal.mul_mem_left _ gp (hpow_w w hw_w k))
                (Ideal.mul_mem_left _ c1 hu_gt))
            rw [Nat.cast_succ]
            have hsub_eq : p * (c1 * u + c2 * w) - gp * c2 * w ^ (k + 1) =
                (p - gp * w ^ k) * (c1 * u + c2 * w) + (gp * w ^ k) * (c1 * u) := by
              rw [pow_succ]; ring
            rw [hsub_eq]; exact add_mem h1 h2
          · intro x1 x2 ⟨g1, hg1⟩ ⟨g2, hg2⟩
            refine ⟨g1 + g2, ?_⟩
            rw [show x1 + x2 - (g1 + g2) * w ^ (k + 1) =
              (x1 - g1 * w ^ (k + 1)) + (x2 - g2 * w ^ (k + 1)) by ring]
            exact add_mem hg1 hg2
    obtain ⟨g0, hg0⟩ := hpow_decomp m hm f hf_uw
    have hw_sub : w - (z + (invz * r) * v ^ b) ∈ weightedIdealGT u v z α β 1 := by
      rw [hw_eq, add_sub_cancel_left]; exact Ideal.mul_mem_left _ _ hu_gt
    let z_shift : S := z + (invz * r) * v ^ b
    have hzs_w : z_shift ∈ weightedIdeal u v z α β 1 :=
      add_mem hz_m (Ideal.mul_mem_left _ (invz * r) hvb_w)
    have hpow_diff : ∀ t : ℕ, 1 ≤ t →
        w ^ t - z_shift ^ t ∈ weightedIdealGT u v z α β (t : ℚ) := fun t ht ↦ by
      induction t with
      | zero => omega
      | succ t iht =>
        by_cases ht0 : t = 0
        · subst ht0; simpa using hw_sub
        · rw [pow_succ, pow_succ, Nat.cast_succ,
            show w ^ t * w - z_shift ^ t * z_shift =
              w * (w ^ t - z_shift ^ t) + z_shift ^ t * (w - z_shift) by ring]
          have h1 : w * (w ^ t - z_shift ^ t) ∈ weightedIdealGT u v z α β ((t : ℚ) + 1) := by
            rw [add_comm (t : ℚ) 1]
            exact weightedIdeal_mul_weightedIdealGT_le u v z α β 1 (t : ℚ)
              (Ideal.mul_mem_mul hw_w (iht (by omega)))
          exact add_mem h1 (weightedIdeal_mul_weightedIdealGT_le u v z α β (t : ℚ) 1
            (Ideal.mul_mem_mul (hpow_w z_shift hzs_w t) hw_sub))
    have hf_sub : f - g0 * z_shift ^ m ∈ weightedIdealGT u v z α β m := by
      rw [show f - g0 * z_shift ^ m = (f - g0 * w ^ m) + g0 * (w ^ m - z_shift ^ m) by ring]
      exact add_mem hg0 (Ideal.mul_mem_left _ g0 (hpow_diff m hm))
    have hf_w : f ∈ weightedIdeal u v z α β m := by
      rw [show f = g0 * z_shift ^ m + (f - g0 * z_shift ^ m) by ring]
      exact add_mem (Ideal.mul_mem_left _ g0 (hpow_w z_shift hzs_w m))
        (weightedIdealGT_le_weightedIdeal _ _ _ _ _ _ hf_sub)
    let F : MvPolynomial (Fin 3) S := C g0 * (X 2 + C (invz * r) * X 1 ^ b) ^ m
    have hF_eval : eval (paramTuple u v z) F = g0 * z_shift ^ m := by
      simp [F, z_shift]
    have hF_hom : IsWeightedHomogeneous3 α β m F := by
      have hF_sum : F = ∑ k ∈ Finset.range (m + 1),
          monomial (Finsupp.single 2 k + Finsupp.single 1 (b * (m - k)))
            (g0 * (invz * r) ^ (m - k) * (m.choose k : S)) := by
        dsimp only [F]; rw [add_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [mul_pow, ← C_pow, ← pow_mul, monomial_eq,
          Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three, Fin.prod_univ_three]
        simp only [Finsupp.single_eq_same, show (Finsupp.single (2 : Fin 3) k) 0 = 0 by simp,
          show (Finsupp.single (2 : Fin 3) k) 1 = 0 by simp,
          show (Finsupp.single (1 : Fin 3) (b * (m - k))) 0 = 0 by simp,
          show (Finsupp.single (1 : Fin 3) (b * (m - k))) 2 = 0 by simp,
          pow_zero, one_mul, mul_one, map_mul, map_natCast]
        ring
      intro s hs
      rw [mem_support_iff, hF_sum, coeff_sum] at hs
      by_contra hne
      apply hs; refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [coeff_monomial]; simp only [ite_eq_right_iff]; intro heq
      exfalso; apply hne; rw [← heq]
      have hkm : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      let t : Fin 3 →₀ ℕ := Finsupp.single 2 k + Finsupp.single 1 (b * (m - k))
      have ht0 : t 0 = 0 := by simp [t]
      have ht1 : t 1 = b * (m - k) := by simp [t]
      have ht2 : t 2 = k := by simp [t]
      change monomialWeight α β t = (m : ℚ)
      rw [monomialWeight_def, ht0, ht1, ht2, Nat.cast_zero, zero_mul, zero_add, Nat.cast_mul,
        mul_assoc, mul_comm ((m - k : ℕ) : ℚ), ← mul_assoc]
      dsimp only [β]
      rw [mul_inv_cancel₀ hb_q.ne', one_mul, Nat.cast_sub hkm]; ring
    have hwin : weightedInitialForm hdim hspan hα hβ m hf_w =
        C (residue S g0) * (X 2 + C (residue S (invz * r)) * X 0 ^ 0 * X 1 ^ b) ^ m := by
      rw [weightedInitialForm_eq_of_sub_mem hdim hspan hα hβ m hf_w hF_hom (hF_eval.symm ▸ hf_sub)]
      simp [F, map_mul, map_pow, map_add]
    have hg0_ne : residue S g0 ≠ 0 := fun h0 ↦ by
      have hc := congrArg (fun p ↦ p.coeff (Finsupp.single 2 m)) hwin
      rw [h0, map_zero, zero_mul, coeff_weightedInitialForm] at hc
      have hwm : monomialWeight α β (Finsupp.single 2 m) = (m : ℚ) := by
        rw [monomialWeight_def]; simp
      simp only [hwm, ↓reduceIte, AddMonoidAlgebra.coeff_zero] at hc
      exact hreg hc
    have hlam_ne : residue S (invz * r) ≠ 0 := by
      have hu : IsUnit (invz * r) := (uz⁻¹).isUnit.mul hr_unit
      exact (IsUnit.map (residue S) hu).ne_zero
    exact hprep.2 0 b (by omega) ⟨α, β, hα, hβ, hwt, hf_w, residue S g0, residue S (invz * r),
      hg0_ne, hlam_ne, hwin⟩
  refine le_antisymm
    (Ideal.span_le.mpr (by rintro x (rfl | rfl); exacts [Ideal.subset_span (by simp), hz1_in])) ?_
  rw [Ideal.mem_span_pair] at hz1_in
  obtain ⟨a_u, a_z, haz_eq⟩ := hz1_in
  have haz_unit : IsUnit a_z := by
    by_contra hnu
    have hz1_bad : z1 ∈ Ideal.span ({u, v} : Set S) ⊔ maximalIdeal S * Ideal.span {z} := by
      rw [← haz_eq]
      exact Submodule.add_mem_sup (Ideal.mul_mem_left _ a_u (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_mul ((mem_maximalIdeal _).mpr hnu) (Ideal.subset_span rfl))
    exact hreg (taylorCoeff_zpow_eq_zero_of_mem_curve_nonunit hdim hspan hm hf hz1_bad)
  obtain ⟨uz, huz⟩ := haz_unit
  rw [Ideal.span_le]; intro x hx
  rcases hx with rfl | rfl
  · exact Ideal.subset_span (by simp)
  · have hz_eq : x = ↑uz⁻¹ * z1 + -(↑uz⁻¹ * a_u) * u := by
      have h1 : (↑uz⁻¹ : S) * a_z = 1 := by simp [← huz]
      linear_combination -x * h1 + ↑uz⁻¹ * haz_eq
    rw [hz_eq]
    exact add_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

/-- When `0 < α ≤ 1`, the equal-weight ideals `weightedIdeal u v z α α q` and
`weightedIdealGT u v z α α q` depend only on `z` and the maximal ideal `⟨u, v, z⟩`. -/
theorem weightedIdeal_eq_of_same_z [IsLocalRing S]
    {u v u' v' z : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (hspan' : Ideal.span {u', v', z} = maximalIdeal S) {α q : ℚ} (hα1 : α ≤ 1) :
    weightedIdeal u' v' z α α q = weightedIdeal u v z α α q ∧
    weightedIdealGT u' v' z α α q = weightedIdealGT u v z α α q := by
  have hle_both : ∀ (a b a' b' : S), Ideal.span {a, b, z} = maximalIdeal S →
      Ideal.span {a', b', z} = maximalIdeal S →
      weightedIdeal a' b' z α α q ≤ weightedIdeal a b z α α q ∧
      weightedIdealGT a' b' z α α q ≤ weightedIdealGT a b z α α q := by
    intro a b a' b' hsp hsp'
    have hm_le : maximalIdeal S ≤ weightedIdeal a b z α α α := by
      rw [← hsp, Ideal.span_le]; rintro w (hw | hw | hw)
      · rw [hw]; simpa using monomial_mem_weightedIdeal a b z (α := α) (β := α) (r := α)
          (i := 1) (j := 0) (l := 0) (by simp)
      · rw [hw]; simpa using monomial_mem_weightedIdeal a b z (α := α) (β := α) (r := α)
          (i := 0) (j := 1) (l := 0) (by simp)
      · rw [hw]; simpa using monomial_mem_weightedIdeal a b z (α := α) (β := α) (r := α)
          (i := 0) (j := 0) (l := 1) (by simpa using hα1)
    have hpow_m : ∀ k : ℕ, ∀ x ∈ maximalIdeal S, x ^ k ∈ weightedIdeal a b z α α ((k : ℚ) * α) := by
      intro k x hx; induction k with
      | zero =>
        simp only [CharP.cast_eq_zero, zero_mul, pow_zero]
        exact Ideal.subset_span ⟨0, 0, 0, by simp, by simp⟩
      | succ k ih =>
        rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
        exact weightedIdeal_mul_le a b z α α ((k : ℚ) * α) α (Ideal.mul_mem_mul ih (hm_le hx))
    have ha' : a' ∈ maximalIdeal S := hsp' ▸ Ideal.subset_span (by simp)
    have hb' : b' ∈ maximalIdeal S := hsp' ▸ Ideal.subset_span (by simp)
    have hmon (i j l : ℕ) : a' ^ i * b' ^ j * z ^ l ∈
        weightedIdeal a b z α α ((i : ℚ) * α + (j : ℚ) * α + (l : ℚ)) := by
      have hz_l : z ^ l ∈ weightedIdeal a b z α α (l : ℚ) := by
        simpa using monomial_mem_weightedIdeal a b z (α := α) (β := α) (r := (l : ℚ))
          (i := 0) (j := 0) (l := l) (by simp)
      have hab' := weightedIdeal_mul_le a b z α α ((i : ℚ) * α) ((j : ℚ) * α)
        (Ideal.mul_mem_mul (hpow_m i a' ha') (hpow_m j b' hb'))
      exact weightedIdeal_mul_le a b z α α _ (l : ℚ) (Ideal.mul_mem_mul hab' hz_l)
    refine ⟨?_, ?_⟩
    · refine Ideal.span_le.mpr ?_; rintro _ ⟨i, j, l, hge, rfl⟩
      exact weightedIdeal_anti _ _ _ _ _ hge (hmon i j l)
    · refine Ideal.span_le.mpr ?_; rintro _ ⟨i, j, l, hgt, rfl⟩
      exact (weightedIdeal_le_weightedIdealGT_of_lt _ _ _ _ _ hgt) (hmon i j l)
  have h1 := hle_both u v u' v' hspan hspan'
  have h2 := hle_both u' v' u v hspan' hspan
  exact ⟨le_antisymm h1.1 h2.1, le_antisymm h1.2 h2.2⟩

/-- Scaling `z` by a unit preserves `weightedIdeal` and `weightedIdealGT`. -/
theorem weightedIdeal_unit_z {u v z : S} (w : Sˣ) (α β q : ℚ) :
    weightedIdeal u v (↑w * z) α β q = weightedIdeal u v z α β q ∧
    weightedIdealGT u v (↑w * z) α β q = weightedIdealGT u v z α β q := by
  have hle : ∀ (z1 z2 : S) (c : S), z1 = c * z2 →
      weightedIdeal u v z1 α β q ≤ weightedIdeal u v z2 α β q ∧
      weightedIdealGT u v z1 α β q ≤ weightedIdealGT u v z2 α β q := by
    intro z1 z2 c hcz
    refine ⟨?_, ?_⟩
    · refine Ideal.span_le.mpr ?_; rintro _ ⟨i, j, l, hge, rfl⟩
      rw [hcz, mul_pow, show u ^ i * v ^ j * (c ^ l * z2 ^ l) =
        c ^ l * (u ^ i * v ^ j * z2 ^ l) by ring]
      exact Ideal.mul_mem_left _ _ (monomial_mem_weightedIdeal u v z2 hge)
    · refine Ideal.span_le.mpr ?_; rintro _ ⟨i, j, l, hgt, rfl⟩
      rw [hcz, mul_pow, show u ^ i * v ^ j * (c ^ l * z2 ^ l) =
        c ^ l * (u ^ i * v ^ j * z2 ^ l) by ring]
      exact Ideal.mul_mem_left _ _ (monomial_mem_weightedIdealGT u v z2 hgt)
  have h1 := hle (↑w * z) z (↑w) rfl
  have h2 := hle z (↑w * z) (↑w⁻¹) (by simp [← mul_assoc])
  exact ⟨le_antisymm h1.1 h2.1, le_antisymm h1.2 h2.2⟩

/-- Helper: if `z' = z + g` with `g ∈ weightedIdealGT u v z α β 1`, then
`weightedIdeal u v z' α β q = weightedIdeal u v z α β q`,
`weightedIdealGT u v z' α β q = weightedIdealGT u v z α β q`, and the weighted initial form of any
`f ∈ weightedIdeal u v z α β m` is unchanged. -/
theorem weightedInitialForm_eq_of_sub_mem_gt [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z z' f : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (hspan' : Ideal.span {u, v, z'} = maximalIdeal S)
    {α β : ℚ} (hα : 0 < α) (hβ : 0 < β) {m : ℕ}
    (hgt : z' - z ∈ weightedIdealGT u v z α β 1)
    (hf : f ∈ weightedIdeal u v z α β m) :
    (f ∈ weightedIdeal u v z' α β m) ∧
    (∀ hf' : f ∈ weightedIdeal u v z' α β m,
      weightedInitialForm hdim hspan' hα hβ m hf' =
        weightedInitialForm hdim hspan hα hβ m hf) := by
  classical
  have hmon_le (z1 z2 : S) (hz1 : z1 ∈ weightedIdeal u v z2 α β 1) (q : ℚ) :
      weightedIdeal u v z1 α β q ≤ weightedIdeal u v z2 α β q ∧
      weightedIdealGT u v z1 α β q ≤ weightedIdealGT u v z2 α β q := by
    have hpow : ∀ l : ℕ, z1 ^ l ∈ weightedIdeal u v z2 α β (l : ℚ) := fun l ↦ by
      induction l with
      | zero =>
        simp only [CharP.cast_eq_zero, pow_zero]
        exact Ideal.subset_span ⟨0, 0, 0, by simp, by simp⟩
      | succ l ih =>
        rw [pow_succ, Nat.cast_succ]
        exact weightedIdeal_mul_le u v z2 α β (l : ℚ) 1 (Ideal.mul_mem_mul ih hz1)
    have hmon (i j l : ℕ) : u ^ i * v ^ j * z1 ^ l ∈
        weightedIdeal u v z2 α β ((i : ℚ) * α + (j : ℚ) * β + (l : ℚ)) := by
      have huv : u ^ i * v ^ j ∈ weightedIdeal u v z2 α β ((i : ℚ) * α + (j : ℚ) * β) := by
        simpa using monomial_mem_weightedIdeal u v z2 (α := α) (β := β)
          (r := (i : ℚ) * α + (j : ℚ) * β) (i := i) (j := j) (l := 0) (by simp)
      exact weightedIdeal_mul_le u v z2 α β _ (l : ℚ) (Ideal.mul_mem_mul huv (hpow l))
    refine ⟨?_, ?_⟩
    · refine Ideal.span_le.mpr ?_; rintro _ ⟨i, j, l, hge, rfl⟩
      exact weightedIdeal_anti _ _ _ _ _ hge (hmon i j l)
    · refine Ideal.span_le.mpr ?_; rintro _ ⟨i, j, l, hgt', rfl⟩
      exact (weightedIdeal_le_weightedIdealGT_of_lt _ _ _ _ _ hgt') (hmon i j l)
  have hle_z' : ∀ q : ℚ, weightedIdeal u v z α β q ≤ weightedIdeal u v z' α β q ∧
      weightedIdealGT u v z α β q ≤ weightedIdealGT u v z' α β q := by
    have hz_in : z ∈ weightedIdeal u v z' α β 1 := by
      have hz'1 : z' ∈ weightedIdeal u v z' α β 1 := by
        simpa using monomial_mem_weightedIdeal u v z' (α := α) (β := β) (r := 1)
          (i := 0) (j := 0) (l := 1) (by simp)
      have hstep : weightedIdealGT u v z α β 1 ≤
          weightedIdealGT u v z' α β 1 ⊔ maximalIdeal S * Ideal.span {z} := by
        refine Ideal.span_le.mpr ?_; rintro _ ⟨i, j, l, hlt1, rfl⟩
        cases l with
        | zero => exact Ideal.mem_sup_left (by simpa using monomial_mem_weightedIdealGT u v z' hlt1)
        | succ l' =>
          have hijl : 1 ≤ i + j + l' := by
            by_contra h0; push Not at h0
            have hi : i = 0 := by omega
            have hj : j = 0 := by omega
            have hl : l' = 0 := by omega
            subst hi; subst hj; subst hl; simp at hlt1
          have hmem_m : u ^ i * v ^ j * z ^ l' ∈ maximalIdeal S := by
            have hu : u ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
            have hv : v ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
            have hz : z ∈ maximalIdeal S := hspan ▸ Ideal.subset_span (by simp)
            rcases (show 1 ≤ i ∨ 1 ≤ j ∨ 1 ≤ l' by omega) with hi | hj | hl
            · rw [show u ^ i * v ^ j * z ^ l' = (u ^ (i - 1) * v ^ j * z ^ l') * u by
                have h1 : u ^ (i - 1) * u = u ^ i := by rw [← pow_succ, Nat.sub_add_cancel hi]
                linear_combination -v ^ j * z ^ l' * h1]
              exact Ideal.mul_mem_left _ _ hu
            · rw [show u ^ i * v ^ j * z ^ l' = (u ^ i * v ^ (j - 1) * z ^ l') * v by
                have h1 : v ^ (j - 1) * v = v ^ j := by rw [← pow_succ, Nat.sub_add_cancel hj]
                linear_combination -u ^ i * z ^ l' * h1]
              exact Ideal.mul_mem_left _ _ hv
            · rw [show u ^ i * v ^ j * z ^ l' = (u ^ i * v ^ j * z ^ (l' - 1)) * z by
                have h1 : z ^ (l' - 1) * z = z ^ l' := by rw [← pow_succ, Nat.sub_add_cancel hl]
                linear_combination -u ^ i * v ^ j * h1]
              exact Ideal.mul_mem_left _ _ hz
          rw [pow_succ, ← mul_assoc]
          exact Ideal.mem_sup_right (Ideal.mul_mem_mul hmem_m (Ideal.subset_span rfl))
      have hsup : Ideal.span {z} ≤
          weightedIdeal u v z' α β 1 ⊔ maximalIdeal S • Ideal.span {z} := by
        rw [Ideal.span_singleton_le_iff_mem, smul_eq_mul]
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hstep hgt)
        have hmem_z : (z' - a) + (-b) ∈
            weightedIdeal u v z' α β 1 ⊔ maximalIdeal S * Ideal.span {z} :=
          Submodule.add_mem_sup (sub_mem hz'1 (weightedIdealGT_le_weightedIdeal _ _ _ _ _ _ ha))
            (neg_mem hb)
        rwa [show (z' - a) + (-b) = z by linear_combination -hab] at hmem_z
      have hz_le := Submodule.le_of_le_smul_of_le_jacobson
        (Submodule.fg_span_singleton z)
        (by rw [IsLocalRing.ringJacobson_eq_maximalIdeal])
        hsup
      exact hz_le (Ideal.subset_span rfl)
    exact hmon_le z z' hz_in
  have hge_z' : ∀ q : ℚ, weightedIdeal u v z' α β q ≤ weightedIdeal u v z α β q ∧
      weightedIdealGT u v z' α β q ≤ weightedIdealGT u v z α β q := by
    have hz'_in : z' ∈ weightedIdeal u v z α β 1 := by
      have hz1 : z ∈ weightedIdeal u v z α β 1 := by
        simpa using monomial_mem_weightedIdeal u v z (α := α) (β := β) (r := 1)
          (i := 0) (j := 0) (l := 1) (by simp)
      rw [show z' = z + (z' - z) by ring]
      exact add_mem hz1 (weightedIdealGT_le_weightedIdeal _ _ _ _ _ _ hgt)
    exact hmon_le z' z hz'_in
  have hgt_eq : weightedIdealGT u v z' α β m = weightedIdealGT u v z α β m :=
    le_antisymm (hge_z' m).2 (hle_z' m).2
  refine ⟨(hle_z' m).1 hf, fun hf' ↦ ?_⟩
  obtain ⟨Ngt, hNgt⟩ := span_pow_le_weightedIdealGT u v z hα hβ (m : ℚ)
  let P_t := taylorPoly hdim hspan f Ngt
  let F : MvPolynomial (Fin 3) S :=
    ∑ s ∈ P_t.support.filter (fun s ↦ monomialWeight α β s = (m : ℚ)), monomial s (P_t.coeff s)
  have hF_hom : IsWeightedHomogeneous3 α β m F := by
    intro s hs; rw [mem_support_iff] at hs
    by_contra hne; apply hs; dsimp only [F]; rw [coeff_sum]
    refine Finset.sum_eq_zero fun t ht ↦ ?_
    rw [coeff_monomial]; simp only [ite_eq_right_iff]; intro hts
    exact absurd (hts ▸ (Finset.mem_filter.mp ht).2) hne
  have hP_ge : ∀ t ∈ P_t.support, (m : ℚ) ≤ monomialWeight α β t := fun t ht ↦
    (mem_weightedIdeal_iff_taylorCoeff hdim hspan hα hβ (m : ℚ) f).mp hf t fun h0 ↦ by
      apply mem_support_iff.mp ht; rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
  have hsub_gt : f - eval (paramTuple u v z) F ∈ weightedIdealGT u v z α β m := by
    have hsub := sub_eval_taylorPoly_eq_remainder hdim hspan f Ngt
    have hP_split : eval (paramTuple u v z) P_t = eval (paramTuple u v z) F +
        ∑ t ∈ P_t.support.filter (fun t ↦ monomialWeight α β t ≠ (m : ℚ)),
          P_t.coeff t * (u ^ t 0 * v ^ t 1 * z ^ t 2) := by
      conv_lhs => rw [P_t.as_sum, map_sum]
      rw [← Finset.sum_filter_add_sum_filter_not P_t.support
        (fun t ↦ monomialWeight α β t = (m : ℚ))]
      congr 1
      · dsimp only [F]; rw [map_sum]
      · refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
          paramTuple_zero, paramTuple_one, paramTuple_two]
    have hrem : (taylorRemainder hdim hspan f Ngt).1 ∈ weightedIdealGT u v z α β m := by
      rw [hspan] at hNgt; exact hNgt (taylorRemainder hdim hspan f Ngt).2
    rw [show f - eval (paramTuple u v z) F =
      (∑ t ∈ P_t.support.filter (fun t ↦ monomialWeight α β t ≠ (m : ℚ)),
        P_t.coeff t * (u ^ t 0 * v ^ t 1 * z ^ t 2)) + (taylorRemainder hdim hspan f Ngt).1 by
        linear_combination hsub + hP_split]
    refine add_mem (Ideal.sum_mem _ fun t ht ↦ ?_) hrem
    have hgt_t : (m : ℚ) < monomialWeight α β t :=
      lt_of_le_of_ne (hP_ge t (Finset.mem_filter.mp ht).1) (Finset.mem_filter.mp ht).2.symm
    exact Ideal.mul_mem_left _ _ (monomial_mem_weightedIdealGT u v z hgt_t)
  have hF_diff : eval (paramTuple u v z') F - eval (paramTuple u v z) F ∈
      weightedIdealGT u v z α β m := by
    dsimp only [F]; rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Ideal.sum_mem _ fun s hs ↦ ?_
    rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three, Fin.prod_univ_three,
      paramTuple_zero, paramTuple_one, paramTuple_two, paramTuple_zero, paramTuple_one,
      paramTuple_two, ← mul_sub, ← mul_sub]
    have hws : monomialWeight α β s = (m : ℚ) := (Finset.mem_filter.mp hs).2
    have hpow_sub : z' ^ s 2 - z ^ s 2 ∈ weightedIdealGT u v z α β (s 2 : ℚ) := by
      have hzeq : z' = z + (z' - z) := by ring
      rw [hzeq, add_pow, Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.choose_self,
        Nat.cast_one, mul_one, mul_one, add_sub_cancel_right]
      refine Ideal.sum_mem _ fun t ht ↦ ?_
      have hlt : t < s 2 := Finset.mem_range.mp ht
      have hpow_gt : ∀ k : ℕ, 1 ≤ k → (z' - z) ^ k ∈ weightedIdealGT u v z α β (k : ℚ) := by
        intro k hk; induction k with
        | zero => omega
        | succ k ih =>
          by_cases hk0 : k = 0
          · subst hk0; simpa using hgt
          · rw [pow_succ, Nat.cast_succ]
            exact weightedIdeal_mul_weightedIdealGT_le u v z α β (k : ℚ) 1
              (Ideal.mul_mem_mul (weightedIdealGT_le_weightedIdeal _ _ _ _ _ _ (ih (by omega))) hgt)
      have hz_mem : z ^ t ∈ weightedIdeal u v z α β (t : ℚ) := by
        simpa using monomial_mem_weightedIdeal u v z (α := α) (β := β) (r := (t : ℚ))
          (i := 0) (j := 0) (l := t) (by simp)
      have hmul := weightedIdeal_mul_weightedIdealGT_le u v z α β (t : ℚ) ((s 2 - t : ℕ) : ℚ)
        (Ideal.mul_mem_mul hz_mem (hpow_gt (s 2 - t) (by omega)))
      rw [← Nat.cast_add, Nat.add_sub_cancel' hlt.le] at hmul
      exact Ideal.mul_mem_right _ _ hmul
    have huv_mem : u ^ s 0 * v ^ s 1 ∈
        weightedIdeal u v z α β ((s 0 : ℚ) * α + (s 1 : ℚ) * β) := by
      simpa using monomial_mem_weightedIdeal u v z (α := α) (β := β)
        (r := (s 0 : ℚ) * α + (s 1 : ℚ) * β) (i := s 0) (j := s 1) (l := 0) (by simp)
    have hmul := weightedIdeal_mul_weightedIdealGT_le u v z α β _ (s 2 : ℚ)
      (Ideal.mul_mem_mul huv_mem hpow_sub)
    rw [show (s 0 : ℚ) * α + (s 1 : ℚ) * β + (s 2 : ℚ) = (m : ℚ) from by
      rwa [← monomialWeight_def]] at hmul
    exact Ideal.mul_mem_left _ _ hmul
  have hsub' : f - eval (paramTuple u v z') F ∈ weightedIdealGT u v z' α β m := by
    rw [hgt_eq, show f - eval (paramTuple u v z') F =
      (f - eval (paramTuple u v z) F) -
        (eval (paramTuple u v z') F - eval (paramTuple u v z) F) by ring]
    exact sub_mem hsub_gt hF_diff
  rw [weightedInitialForm_eq_of_sub_mem hdim hspan' hα hβ m hf' hF_hom hsub',
    weightedInitialForm_eq_of_sub_mem hdim hspan hα hβ m hf hF_hom hsub_gt]

/-- Helper: if `1 < d ≤ deltaInv (u, v, z) f m` and `f ∈ 𝔪^m \ 𝔪^(m+1)`, then
`taylorCoeff f (0, 0, m) ≠ 0` and `f - (residueSection c) * z^m ∈ 𝔪^(m+1)`. -/
theorem taylorCoeff_zpow_ne_zero_of_one_lt_deltaInv [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z f : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {m : ℕ} (hf_m : f ∈ maximalIdeal S ^ m) (hf_not : f ∉ maximalIdeal S ^ (m + 1))
    (h1 : (1 : WithTop ℚ) < deltaInv hdim hspan f m) :
    taylorCoeff hdim hspan f (Finsupp.single 2 m) ≠ 0 ∧
      f - residueSection S (taylorCoeff hdim hspan f (Finsupp.single 2 m)) * z ^ m ∈
        maximalIdeal S ^ (m + 1) := by
  have hc_ne : taylorCoeff hdim hspan f (Finsupp.single 2 m) ≠ 0 := fun hc0 ↦ by
    have hf_gt : f ∈ weightedIdealGT u v z 1 1 m := by
      simpa [inv_one] using
        (lt_deltaInv_iff_mem_weightedIdealGT hdim hspan f m zero_lt_one hc0).mp h1
    have hgt_le : weightedIdealGT u v z 1 1 m ≤ maximalIdeal S ^ (m + 1) := by
      refine Ideal.span_le.mpr ?_; rintro _ ⟨i, j, l, hlt, rfl⟩
      have hge : m + 1 ≤ i + j + l := by
        have : (m : ℚ) < ((i + j + l : ℕ) : ℚ) := by push_cast; linarith
        have := Nat.cast_lt.mp this; omega
      have hmon : u ^ i * v ^ j * z ^ l ∈ maximalIdeal S ^ (i + j + l) := by
        rw [← hspan, pow_add, pow_add]
        exact Ideal.mul_mem_mul (Ideal.mul_mem_mul
          (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _)
          (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _))
          (Ideal.pow_mem_pow (Ideal.subset_span (by simp)) _)
      exact Ideal.pow_le_pow_right hge hmon
    exact hf_not (hgt_le hf_gt)
  have hzero : ∀ s : Fin 3 →₀ ℕ, s 0 + s 1 + s 2 = m → s ≠ Finsupp.single 2 m →
      taylorCoeff hdim hspan f s = 0 := by
    intro s hdeg hne
    obtain ⟨d, hd1, hd_le⟩ : ∃ d : ℚ, 1 < d ∧ (d : WithTop ℚ) ≤ deltaInv hdim hspan f m := by
      cases hδ : deltaInv hdim hspan f m with
      | top => exact ⟨2, by norm_num, le_top⟩
      | coe q => exact ⟨q, WithTop.coe_lt_coe.mp (hδ ▸ h1), le_rfl⟩
    have hd_pos : 0 < d := lt_trans zero_lt_one hd1
    have hf_d : f ∈ weightedIdeal u v z d⁻¹ d⁻¹ m :=
      (le_deltaInv_iff_mem_weightedIdeal hdim hspan f m hd_pos).mp hd_le
    have h01 : 0 < s 0 + s 1 := by
      by_contra h0; push Not at h0
      apply hne; ext i; fin_cases i <;> simp <;> omega
    by_contra hcs
    have hge := (mem_weightedIdeal_iff_taylorCoeff hdim hspan (inv_pos.mpr hd_pos)
      (inv_pos.mpr hd_pos) (m : ℚ) f).mp hf_d s hcs
    rw [monomialWeight_def] at hge
    have hd_inv_lt : d⁻¹ < 1 := inv_lt_one_of_one_lt₀ hd1
    have h01_q : (0 : ℚ) < (s 0 : ℚ) + (s 1 : ℚ) := by
      rw [← Nat.cast_add]; exact Nat.cast_pos.mpr h01
    have hdeg_q : (s 0 : ℚ) + (s 1 : ℚ) + (s 2 : ℚ) = (m : ℚ) := by exact_mod_cast hdeg
    nlinarith
  refine ⟨hc_ne, ?_⟩
  let r0 : S := residueSection S (taylorCoeff hdim hspan f (Finsupp.single 2 m))
  have htpoly : taylorPoly hdim hspan f (m + 1) = monomial (Finsupp.single 2 m) r0 := by
    ext s; rw [coeff_taylorPoly, coeff_monomial]
    by_cases hlt : s 0 + s 1 + s 2 < m + 1
    · simp only [hlt, ↓reduceIte]
      by_cases hse : Finsupp.single (2 : Fin 3) m = s
      · subst hse; simp [r0]
      · simp only [hse, ↓reduceIte]
        have htc0 : taylorCoeff hdim hspan f s = 0 := by
          by_cases hdeg : s 0 + s 1 + s 2 = m
          · exact hzero s hdeg (Ne.symm hse)
          · by_contra hne
            have hge := (mem_weightedIdeal_iff_taylorCoeff hdim hspan zero_lt_one zero_lt_one
              (m : ℚ) f).mp (by rwa [weightedIdeal_one_one_eq_pow, hspan]) s hne
            rw [monomialWeight_def] at hge
            have : (m : ℚ) ≤ ((s 0 + s 1 + s 2 : ℕ) : ℚ) := by push_cast; linarith
            have := Nat.cast_le.mp this; omega
        rw [htc0, residueSection_zero]
    · simp only [hlt, ↓reduceIte]
      have hne : Finsupp.single (2 : Fin 3) m ≠ s := fun he ↦ hlt (by subst he; simp)
      simp [hne]
  have hsub_eq := sub_eval_taylorPoly_eq_remainder hdim hspan f (m + 1)
  rw [htpoly, eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_three] at hsub_eq
  have h0 : (Finsupp.single (2 : Fin 3) m) 0 = 0 := by simp
  have h1s : (Finsupp.single (2 : Fin 3) m) 1 = 0 := by simp
  rw [h0, h1s, Finsupp.single_eq_same, pow_zero, pow_zero, one_mul, one_mul,
    paramTuple_two] at hsub_eq
  rw [hsub_eq]; exact (taylorRemainder hdim hspan f (m + 1)).2

/-- Helper: shifting `z` by a finite sum `∑_{k ∈ s} r_k u^(n - k) v^k` of homogeneous weight `1`
at `(n⁻¹, n⁻¹)` shifts `weightedInitialForm` by `X 2 ↦ X 2 - ∑ r_k X₀^(n-k) X₁^k`. -/
private lemma weightedInitialForm_param_change_sum [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z f : S} (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    {n m : ℕ} (hn : 1 ≤ n) (r : Fin (n + 1) → S) (s : Finset (Fin (n + 1)))
    (hf : f ∈ weightedIdeal u v z (n : ℚ)⁻¹ (n : ℚ)⁻¹ m) :
    let h := ∑ k ∈ s, r k * u ^ (n - k.1) * v ^ k.1
    ∃ (hspan' : Ideal.span {u, v, z + h} = maximalIdeal S)
      (hf' : f ∈ weightedIdeal u v (z + h) (n : ℚ)⁻¹ (n : ℚ)⁻¹ m),
      weightedInitialForm hdim hspan' (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
        (inv_pos.mpr (Nat.cast_pos.mpr (by omega))) m hf' =
      aeval ![X 0, X 1, X 2 - ∑ k ∈ s, C (residue S (r k)) * X 0 ^ (n - k.1) * X 1 ^ k.1]
        (weightedInitialForm hdim hspan (inv_pos.mpr (Nat.cast_pos.mpr (by omega)))
          (inv_pos.mpr (Nat.cast_pos.mpr (by omega))) m hf) := by
  classical
  have hn_pos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (by omega)
  have hinv : (0 : ℚ) < (n : ℚ)⁻¹ := inv_pos.mpr hn_pos
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using hspan, by simpa using hf, ?_⟩
    have hcast : ∀ {z1 z2 : S} (hz : z1 = z2) (h1 : Ideal.span {u, v, z1} = maximalIdeal S)
        (h2 : Ideal.span {u, v, z2} = maximalIdeal S)
        (hf1 : f ∈ weightedIdeal u v z1 (n : ℚ)⁻¹ (n : ℚ)⁻¹ m)
        (hf2 : f ∈ weightedIdeal u v z2 (n : ℚ)⁻¹ (n : ℚ)⁻¹ m),
        weightedInitialForm hdim h1 hinv hinv m hf1 =
          weightedInitialForm hdim h2 hinv hinv m hf2 := by
      intro _ _ hz; subst hz; intro _ _ _ _; rfl
    rw [hcast (by simp : z + ∑ k ∈ ∅, r k * u ^ (n - k.1) * v ^ k.1 = z) _ hspan _ hf]
    have hid : aeval ![X 0, X 1, (X 2 : MvPolynomial (Fin 3) (ResidueField S)) - 0] =
        AlgHom.id _ _ := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp
    rw [Finset.sum_empty, hid, AlgHom.id_apply]
  | insert k s hks ih =>
    obtain ⟨hspan_s, hf_s, hwin_s⟩ := ih
    let h_s : S := ∑ j ∈ s, r j * u ^ (n - j.1) * v ^ j.1
    have hkn : n - k.1 + k.1 = n := Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)
    have hab : 1 ≤ n - k.1 + k.1 := by omega
    have hw : ((n - k.1 : ℕ) : ℚ) * (n : ℚ)⁻¹ + (k.1 : ℚ) * (n : ℚ)⁻¹ = 1 := by
      rw [← add_mul, ← Nat.cast_add, hkn, mul_inv_cancel₀ hn_pos.ne']
    have hsum_eq : z + ∑ j ∈ insert k s, r j * u ^ (n - j.1) * v ^ j.1 =
        (z + h_s) + r k * u ^ (n - k.1) * v ^ k.1 := by
      rw [Finset.sum_insert hks]; dsimp only [h_s]; ring
    have hspan_st : Ideal.span {u, v, (z + h_s) + r k * u ^ (n - k.1) * v ^ k.1} =
        maximalIdeal S := (span_param_change_z hab).trans hspan_s
    have hf_st : f ∈ weightedIdeal u v ((z + h_s) + r k * u ^ (n - k.1) * v ^ k.1)
        (n : ℚ)⁻¹ (n : ℚ)⁻¹ m :=
      (weightedIdeal_param_change_z (u := u) (v := v) (z := z + h_s) (r := r k)
        (q := (m : ℚ)) hw).symm ▸ hf_s
    have hspan_ins : Ideal.span {u, v, z + ∑ j ∈ insert k s, r j * u ^ (n - j.1) * v ^ j.1} =
        maximalIdeal S := by rw [hsum_eq]; exact hspan_st
    have hf_ins : f ∈ weightedIdeal u v (z + ∑ j ∈ insert k s, r j * u ^ (n - j.1) * v ^ j.1)
        (n : ℚ)⁻¹ (n : ℚ)⁻¹ m := by rw [hsum_eq]; exact hf_st
    refine ⟨hspan_ins, hf_ins, ?_⟩
    have hcast : ∀ {z1 z2 : S} (hz : z1 = z2) (h1 : Ideal.span {u, v, z1} = maximalIdeal S)
        (h2 : Ideal.span {u, v, z2} = maximalIdeal S)
        (hf1 : f ∈ weightedIdeal u v z1 (n : ℚ)⁻¹ (n : ℚ)⁻¹ m)
        (hf2 : f ∈ weightedIdeal u v z2 (n : ℚ)⁻¹ (n : ℚ)⁻¹ m),
        weightedInitialForm hdim h1 hinv hinv m hf1 =
          weightedInitialForm hdim h2 hinv hinv m hf2 := by
      intro _ _ hz; subst hz; intro _ _ _ _; rfl
    have hstep := weightedInitialForm_param_change_z hdim hspan_s hinv hinv hab hw m hf_s
      (r := r k)
    rw [hcast hsum_eq hspan_ins hspan_st hf_ins hf_st, hstep, hwin_s, ← AlgHom.comp_apply]
    refine AlgHom.congr_fun ?_ _
    apply MvPolynomial.algHom_ext; intro i; fin_cases i
    · simp
    · simp
    · simp only [AlgHom.comp_apply, aeval_X]
      change (aeval ![X 0, X 1, X 2 - C (residue S (r k)) * X 0 ^ (n - k.1) * X 1 ^ k.1])
          (X 2 - ∑ j ∈ s, C (residue S (r j)) * X 0 ^ (n - j.1) * X 1 ^ j.1) =
          X 2 - ∑ j ∈ insert k s, C (residue S (r j)) * X 0 ^ (n - j.1) * X 1 ^ j.1
      simp only [map_sub, map_sum, map_mul, map_pow, aeval_X, aeval_C, algebraMap_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Finset.sum_insert hks]
      ring

/-- **Canonical `δ`-Maximality Theorem**: if `(u, v, z)` is not diagonally solvable,
`f ∈ 𝔪^m \ 𝔪^(m+1)` (`1 ≤ m`), and `1 < deltaInv (u, v, z) f m < ⊤`, then for EVERY regular
system of parameters `(u', v', z')` of `S`, `deltaInv (u', v', z') f m ≤ deltaInv (u, v, z) f m`. -/
theorem deltaInv_le_of_not_diagSolvable [IsRegularLocalRing S]
    (hdim : ringKrullDim S = 3) {u v z u' v' z' f : S}
    (hspan : Ideal.span {u, v, z} = maximalIdeal S)
    (hspan' : Ideal.span {u', v', z'} = maximalIdeal S)
    {m : ℕ} (hm : 1 ≤ m) (hf_m : f ∈ maximalIdeal S ^ m) (hf_not : f ∉ maximalIdeal S ^ (m + 1))
    (h1 : (1 : WithTop ℚ) < deltaInv hdim hspan f m)
    (hfin : deltaInv hdim hspan f m ≠ ⊤)
    (hnd : ¬ IsDiagonalSolvable hdim hspan f m) :
    deltaInv hdim hspan' f m ≤ deltaInv hdim hspan f m := by
  classical
  cases hδ : deltaInv hdim hspan f m with
  | top => exact absurd hδ hfin
  | coe d =>
    have hd1 : 1 < d := WithTop.coe_lt_coe.mp (hδ ▸ h1)
    have hd_pos : 0 < d := by linarith
    by_contra hlt_not; push Not at hlt_not
    have hlt' : (d : WithTop ℚ) < deltaInv hdim hspan' f m := hlt_not
    obtain ⟨d', hd_lt, hd'_le⟩ :
        ∃ d' : ℚ, d < d' ∧ (d' : WithTop ℚ) ≤ deltaInv hdim hspan' f m := by
      cases hδ' : deltaInv hdim hspan' f m with
      | top => exact ⟨d + 1, by linarith, le_top⟩
      | coe e => exact ⟨e, WithTop.coe_lt_coe.mp (hδ' ▸ hlt'), le_rfl⟩
    have hd'1 : 1 < d' := by linarith
    have hd'_pos : 0 < d' := by linarith
    have h1' : (1 : WithTop ℚ) < deltaInv hdim hspan' f m :=
      lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hd'1) hd'_le
    obtain ⟨hc_ne, hfc⟩ := taylorCoeff_zpow_ne_zero_of_one_lt_deltaInv hdim hspan hf_m hf_not h1
    obtain ⟨hc'_ne, hfc'⟩ := taylorCoeff_zpow_ne_zero_of_one_lt_deltaInv hdim hspan' hf_m hf_not h1'
    have hz'_mem : z' ∈ maximalIdeal S := hspan' ▸ Ideal.subset_span (by simp)
    rw [← hspan, mem_span_triple_iff] at hz'_mem
    obtain ⟨a0, b0, w0, hwz'⟩ := hz'_mem
    -- Compare `initialForm` of `f` to show `a0, b0 ∈ 𝔪` and `IsUnit w0`.
    let c0 := taylorCoeff hdim hspan f (Finsupp.single 2 m)
    let c0' := taylorCoeff hdim hspan' f (Finsupp.single 2 m)
    let r0' : S := residueSection S c0'
    have hinit_eq : C c0 * (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m =
        C c0' * (C (residue S a0) * X 0 + C (residue S b0) * X 1 +
          C (residue S w0) * X 2) ^ m := by
      have hf_eq1 : initialForm hdim hspan m hf_m = C c0 * X 2 ^ m := by
        have h := initialForm_eq_of_sub_eval_mem hdim hspan hf_m
          (P := C (residueSection S c0) * X 2 ^ m)
          (by
            have h1 := (isHomogeneous_C (Fin 3) (residueSection S c0)).mul
              ((isHomogeneous_X S (2 : Fin 3)).pow m)
            simpa using h1)
          (by simpa [c0] using hfc)
        simpa [c0, residue_residueSection] using h
      let L : MvPolynomial (Fin 3) S := C a0 * X 0 + C b0 * X 1 + C w0 * X 2
      have hL_hom : L.IsHomogeneous 1 := by
        refine (IsHomogeneous.add (IsHomogeneous.add ?_ ?_) ?_) <;>
          simpa using (isHomogeneous_C _ _).mul (isHomogeneous_X S _)
      have hP_hom : (C r0' * L ^ m).IsHomogeneous m := by
        have hLm : (L ^ m).IsHomogeneous m := by simpa using hL_hom.pow m
        simpa using (isHomogeneous_C _ r0').mul hLm
      have hP_eval : eval (paramTuple u v z) (C r0' * L ^ m) = r0' * z' ^ m := by
        simp only [L, map_mul, map_pow, map_add, eval_C, eval_X, paramTuple_zero,
          paramTuple_one, paramTuple_two, hwz']
      have hf_eq2 := initialForm_eq_of_sub_eval_mem hdim hspan hf_m hP_hom (hP_eval.symm ▸ hfc')
      rw [← hf_eq1, hf_eq2]; simp [L, r0', residue_residueSection]
    have ha0_0 : residue S a0 = 0 := by
      have hev := congrArg (eval ![1, 0, 0]) hinit_eq
      simp only [map_mul, map_pow, map_add, eval_C, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero, add_zero,
        zero_pow (by omega : m ≠ 0)] at hev
      have hpow0 : residue S a0 ^ m = 0 := (mul_eq_zero.mp hev.symm).resolve_left hc'_ne
      exact eq_zero_of_pow_eq_zero hpow0
    have hb0_0 : residue S b0 = 0 := by
      have hev := congrArg (eval ![0, 1, 0]) hinit_eq
      simp only [map_mul, map_pow, map_add, eval_C, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero, add_zero, zero_add,
        zero_pow (by omega : m ≠ 0)] at hev
      have hpow0 : residue S b0 ^ m = 0 := (mul_eq_zero.mp hev.symm).resolve_left hc'_ne
      exact eq_zero_of_pow_eq_zero hpow0
    have hw0_ne : residue S w0 ≠ 0 := fun hw0 ↦ by
      have hev := congrArg (eval ![0, 0, 1]) hinit_eq
      simp only [map_mul, map_pow, map_add, eval_C, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, mul_one, mul_zero, add_zero,
        one_pow, hw0, zero_pow (by omega : m ≠ 0)] at hev
      exact hc_ne hev
    have ha0_m : a0 ∈ maximalIdeal S := Ideal.Quotient.eq_zero_iff_mem.mp ha0_0
    have hb0_m : b0 ∈ maximalIdeal S := Ideal.Quotient.eq_zero_iff_mem.mp hb0_0
    have hw0_unit : IsUnit w0 := notMem_maximalIdeal.mp fun hm' ↦
      hw0_ne (Ideal.Quotient.eq_zero_iff_mem.mpr hm')
    obtain ⟨uw, huw⟩ := hw0_unit
    let z1 : S := ↑uw⁻¹ * z'
    let g : S := ↑uw⁻¹ * (a0 * u + b0 * v)
    have hz1_eq : z1 = z + g := by
      dsimp only [z1, g]; rw [← hwz']
      have h1 : (↑uw⁻¹ : S) * w0 = 1 := by simp [← huw]
      linear_combination z * h1
    have hg_sq : g ∈ maximalIdeal S ^ 2 := by
      rw [pow_two]; refine Ideal.mul_mem_left _ _ (add_mem ?_ ?_)
      · exact Ideal.mul_mem_mul ha0_m (hspan ▸ Ideal.subset_span (by simp))
      · exact Ideal.mul_mem_mul hb0_m (hspan ▸ Ideal.subset_span (by simp))
    have hspan1 : Ideal.span {u, v, z1} = maximalIdeal S :=
      span_eq_maximalIdeal_of_sub_mem_sq hspan (by rw [hz1_eq, add_sub_cancel_left]; exact hg_sq)
    have hspan1' : Ideal.span {u', v', z1} = maximalIdeal S := by
      rw [← hspan']; apply le_antisymm <;> rw [Ideal.span_le]
      · rintro x (rfl | rfl | rfl)
        · exact Ideal.subset_span (by simp)
        · exact Ideal.subset_span (by simp)
        · exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
      · rintro x (rfl | rfl | rfl)
        · exact Ideal.subset_span (by simp)
        · exact Ideal.subset_span (by simp)
        · rw [show x = ↑uw * z1 by simp [z1, ← mul_assoc]]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
    have hf_d' : f ∈ weightedIdeal u v z1 d'⁻¹ d'⁻¹ m := by
      have h1_w : f ∈ weightedIdeal u' v' z' d'⁻¹ d'⁻¹ m :=
        (le_deltaInv_iff_mem_weightedIdeal hdim hspan' f m hd'_pos).mp hd'_le
      have h2_w : weightedIdeal u' v' z1 d'⁻¹ d'⁻¹ m = weightedIdeal u' v' z' d'⁻¹ d'⁻¹ m :=
        (weightedIdeal_unit_z (uw⁻¹) d'⁻¹ d'⁻¹ m).1
      have h3_w := (weightedIdeal_eq_of_same_z hspan1 hspan1' (q := (m : ℚ))
        (inv_le_one_of_one_le₀ hd'1.le)).1
      rw [← h3_w, h2_w]; exact h1_w
    -- Expand `g` modulo `weightedIdealGT u v z d⁻¹ d⁻¹ 1` to extract its lowest `(1, 1)`-part.
    obtain ⟨Ng, hNg⟩ := span_pow_le_weightedIdealGT u v z (inv_pos.mpr hd_pos)
      (inv_pos.mpr hd_pos) 1
    let Pg := taylorPoly hdim hspan g Ng
    let Sg : Finset (Fin 3 →₀ ℕ) :=
      Pg.support.filter (fun s ↦ s 2 = 0 ∧ ((s 0 + s 1 : ℕ) : ℚ) ≤ d)
    have hg_deg2 : ∀ s : Fin 3 →₀ ℕ, taylorCoeff hdim hspan g s ≠ 0 → 2 ≤ s 0 + s 1 + s 2 := by
      intro s hcs
      have hge := (mem_weightedIdeal_iff_taylorCoeff hdim hspan zero_lt_one zero_lt_one
        ((2 : ℕ) : ℚ) g).mp (by rwa [weightedIdeal_one_one_eq_pow, hspan]) s hcs
      rw [monomialWeight_def] at hge
      have : (2 : ℚ) ≤ ((s 0 + s 1 + s 2 : ℕ) : ℚ) := by push_cast at hge ⊢; linarith
      exact Nat.cast_le.mp this
    have hgt_of_not_Sg : ∀ q : ℚ, 0 < q → q ≤ d →
        (∀ s ∈ Sg, q < ((s 0 + s 1 : ℕ) : ℚ)) →
        g ∈ weightedIdealGT u v z q⁻¹ q⁻¹ 1 := by
      intro q hq hqd hall
      have hq_inv : 0 < q⁻¹ := inv_pos.mpr hq
      have hrem : (taylorRemainder hdim hspan g Ng).1 ∈ weightedIdealGT u v z q⁻¹ q⁻¹ 1 := by
        have hle_gt : weightedIdealGT u v z d⁻¹ d⁻¹ 1 ≤ weightedIdealGT u v z q⁻¹ q⁻¹ 1 := by
          refine Ideal.span_le.mpr ?_; rintro _ ⟨i, j, l, hlt1, rfl⟩
          have hinv_le : d⁻¹ ≤ q⁻¹ := inv_anti₀ hq hqd
          refine monomial_mem_weightedIdealGT u v z ?_
          nlinarith [Nat.cast_nonneg (α := ℚ) i, Nat.cast_nonneg (α := ℚ) j]
        rw [hspan] at hNg; exact hle_gt (hNg (taylorRemainder hdim hspan g Ng).2)
      rw [show g = eval (paramTuple u v z) Pg + (taylorRemainder hdim hspan g Ng).1 by
        have := sub_eval_taylorPoly_eq_remainder hdim hspan g Ng; linear_combination this]
      refine add_mem ?_ hrem
      rw [Pg.as_sum, map_sum]
      refine Ideal.sum_mem _ fun s hs ↦ ?_
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
        paramTuple_zero, paramTuple_one, paramTuple_two]
      have hcs : taylorCoeff hdim hspan g s ≠ 0 := fun h0 ↦ by
        apply mem_support_iff.mp hs; rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
      have hdeg2 := hg_deg2 s hcs
      refine Ideal.mul_mem_left _ _ (monomial_mem_weightedIdealGT u v z ?_)
      by_cases hs2 : s 2 = 0
      · by_cases hle_d : ((s 0 + s 1 : ℕ) : ℚ) ≤ d
        · have hgt_q := hall s (Finset.mem_filter.mpr ⟨hs, hs2, hle_d⟩)
          rw [hs2, Nat.cast_zero, add_zero, ← add_mul, ← Nat.cast_add, ← div_eq_mul_inv]
          exact (one_lt_div hq).mpr hgt_q
        · push Not at hle_d
          rw [hs2, Nat.cast_zero, add_zero, ← add_mul, ← Nat.cast_add, ← div_eq_mul_inv]
          exact (one_lt_div hq).mpr (by linarith)
      · have hs2_pos : 1 ≤ s 2 := by omega
        by_cases hs2_ge2 : 2 ≤ s 2
        · have : (2 : ℚ) ≤ (s 2 : ℚ) := by exact_mod_cast hs2_ge2
          have : 0 ≤ (s 0 : ℚ) * q⁻¹ := mul_nonneg (Nat.cast_nonneg _) hq_inv.le
          have : 0 ≤ (s 1 : ℚ) * q⁻¹ := mul_nonneg (Nat.cast_nonneg _) hq_inv.le
          linarith
        · have hs2_eq1 : s 2 = 1 := by omega
          have h01 : 1 ≤ s 0 + s 1 := by omega
          have h01_q : (0 : ℚ) < ((s 0 + s 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
          have hpos_t : 0 < ((s 0 : ℚ) + (s 1 : ℚ)) * q⁻¹ := by
            rw [← Nat.cast_add]; exact mul_pos h01_q hq_inv
          rw [hs2_eq1, Nat.cast_one]; linarith
    -- For any `0 < q < d'`, `weightedInitialForm (u, v, z1)` at `(q⁻¹, q⁻¹)` is `C _ * X 2 ^ m`.
    have hwin1_pure (q : ℚ) (hq : 0 < q) (hqd' : q < d') :
        ∃ hf1 : f ∈ weightedIdeal u v z1 q⁻¹ q⁻¹ m,
          weightedInitialForm hdim hspan1 (inv_pos.mpr hq) (inv_pos.mpr hq) m hf1 =
            C (taylorCoeff hdim hspan1 f (Finsupp.single 2 m)) * X 2 ^ m := by
      have hq_inv : 0 < q⁻¹ := inv_pos.mpr hq
      have hd'_inv : 0 < d'⁻¹ := inv_pos.mpr hd'_pos
      have hlt_inv : d'⁻¹ < q⁻¹ := inv_strictAnti₀ hq hqd'
      have hle_w : weightedIdeal u v z1 d'⁻¹ d'⁻¹ m ≤ weightedIdeal u v z1 q⁻¹ q⁻¹ m := by
        refine Ideal.span_le.mpr ?_; rintro _ ⟨i, j, l, hge, rfl⟩
        refine monomial_mem_weightedIdeal u v z1 ?_
        nlinarith [Nat.cast_nonneg (α := ℚ) i, Nat.cast_nonneg (α := ℚ) j]
      have hf1 : f ∈ weightedIdeal u v z1 q⁻¹ q⁻¹ m := hle_w hf_d'
      refine ⟨hf1, ?_⟩
      ext s; rw [coeff_weightedInitialForm]
      have hmon : (C (taylorCoeff hdim hspan1 f (Finsupp.single 2 m)) *
          (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m).coeff s =
          if Finsupp.single 2 m = s then taylorCoeff hdim hspan1 f (Finsupp.single 2 m) else 0 := by
        rw [show C (taylorCoeff hdim hspan1 f (Finsupp.single 2 m)) *
            (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m =
            monomial (Finsupp.single 2 m) (taylorCoeff hdim hspan1 f (Finsupp.single 2 m)) by
          rw [monomial_eq]; simp, coeff_monomial]
      rw [hmon]
      split_ifs with hws hse hse
      · subst hse; rfl
      · by_contra hcs
        have hge' := (mem_weightedIdeal_iff_taylorCoeff hdim hspan1 hd'_inv hd'_inv (m : ℚ) f).mp
          hf_d' s hcs
        rw [monomialWeight_def] at hws hge'
        have h01 : 0 < (s 0 : ℚ) + (s 1 : ℚ) := by
          by_contra h0; push Not at h0
          have hs0 : s 0 = 0 := Nat.cast_eq_zero (R := ℚ).mp (by
            linarith [Nat.cast_nonneg (α := ℚ) (s 0), Nat.cast_nonneg (α := ℚ) (s 1)])
          have hs1 : s 1 = 0 := Nat.cast_eq_zero (R := ℚ).mp (by
            linarith [Nat.cast_nonneg (α := ℚ) (s 0), Nat.cast_nonneg (α := ℚ) (s 1)])
          have hs2 : s 2 = m := by
            rw [hs0, hs1, Nat.cast_zero, zero_mul, zero_add, zero_add] at hws
            exact Nat.cast_injective hws
          apply hse; ext i; fin_cases i <;> simp [hs0, hs1, ← hs2]
        nlinarith
      · subst hse; exfalso; apply hws; rw [monomialWeight_def]; simp
      · rfl
    by_cases hSg_empty : Sg = ∅
    · have hg_gt : g ∈ weightedIdealGT u v z d⁻¹ d⁻¹ 1 :=
        hgt_of_not_Sg d hd_pos le_rfl (by rw [hSg_empty]; simp)
      have hf_d : f ∈ weightedIdeal u v z d⁻¹ d⁻¹ m :=
        (le_deltaInv_iff_mem_weightedIdeal hdim hspan f m hd_pos).mp (le_of_eq hδ.symm)
      obtain ⟨hf1_d, hwin1_d⟩ := hwin1_pure d hd_pos hd_lt
      have hwin_eq := (weightedInitialForm_eq_of_sub_mem_gt hdim hspan hspan1
        (inv_pos.mpr hd_pos) (inv_pos.mpr hd_pos) (by rw [hz1_eq, add_sub_cancel_left]; exact hg_gt)
        hf_d).2 hf1_d
      obtain ⟨p, hp, hsum_p⟩ := exists_min_sum_point hdim hspan f m hδ
      obtain ⟨s, hs_lt, hcs, rfl⟩ := hp
      have hws : monomialWeight d⁻¹ d⁻¹ s = (m : ℚ) := by
        rw [projPoint_fst_eq, projPoint_snd_eq] at hsum_p
        have hden : (0 : ℚ) < (m : ℚ) - (s 2 : ℚ) := sub_pos.mpr (Nat.cast_lt.mpr hs_lt)
        have hadd : (s 0 : ℚ) + (s 1 : ℚ) = d * ((m : ℚ) - (s 2 : ℚ)) := by
          rw [← add_div, div_eq_iff hden.ne'] at hsum_p; exact hsum_p
        rw [monomialWeight_def, ← add_mul, hadd, mul_assoc, mul_comm ((m : ℚ) - _), ← mul_assoc,
          mul_inv_cancel₀ hd_pos.ne', one_mul]; ring
      have hc_eq := congrArg (fun q ↦ q.coeff s) (hwin_eq.symm.trans hwin1_d)
      rw [coeff_weightedInitialForm] at hc_eq
      simp only [hws, ↓reduceIte] at hc_eq
      have hmon0 : (C (taylorCoeff hdim hspan1 f (Finsupp.single 2 m)) *
          (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m).coeff s = 0 := by
        have hne_s : Finsupp.single (2 : Fin 3) m ≠ s := fun heq ↦ by
          have := congrArg (fun t : Fin 3 →₀ ℕ ↦ t 2) heq; simp at this; omega
        rw [show C (taylorCoeff hdim hspan1 f (Finsupp.single 2 m)) *
            (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m =
            monomial (Finsupp.single 2 m) (taylorCoeff hdim hspan1 f (Finsupp.single 2 m)) by
              rw [monomial_eq]; simp,
          coeff_monomial]; simp [hne_s]
      exact hcs (hc_eq.trans hmon0)
    · obtain ⟨s_min, hs_min, hmin⟩ :=
        Sg.exists_min_image (fun s ↦ s 0 + s 1) (Finset.nonempty_iff_ne_empty.mpr hSg_empty)
      let k : ℕ := s_min 0 + s_min 1
      have hs_min_f := Finset.mem_filter.mp hs_min
      have hcs_min : taylorCoeff hdim hspan g s_min ≠ 0 := fun h0 ↦ by
        apply mem_support_iff.mp hs_min_f.1; rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
      have hk_ge2 : 2 ≤ k := by
        have := hg_deg2 s_min hcs_min; rw [hs_min_f.2.1, add_zero] at this; exact this
      have hk_pos : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
      have hk_inv : 0 < (k : ℚ)⁻¹ := inv_pos.mpr hk_pos
      have hk_le_d : (k : ℚ) ≤ d := by exact_mod_cast hs_min_f.2.2
      have hk_lt_d' : (k : ℚ) < d' := lt_of_le_of_lt hk_le_d hd_lt
      let r_k : Fin (k + 1) → S := fun j ↦
        Pg.coeff (Finsupp.single 0 (k - j.1) + Finsupp.single 1 j.1)
      let h_k : S := ∑ j : Fin (k + 1), r_k j * u ^ (k - j.1) * v ^ j.1
      have hgk_gt : g - h_k ∈ weightedIdealGT u v z (k : ℚ)⁻¹ (k : ℚ)⁻¹ 1 := by
        have hrem : (taylorRemainder hdim hspan g Ng).1 ∈
            weightedIdealGT u v z (k : ℚ)⁻¹ (k : ℚ)⁻¹ 1 := by
          have hle_gt : weightedIdealGT u v z d⁻¹ d⁻¹ 1 ≤
              weightedIdealGT u v z (k : ℚ)⁻¹ (k : ℚ)⁻¹ 1 := by
            refine Ideal.span_le.mpr ?_; rintro _ ⟨i, j, l, hlt1, rfl⟩
            have hinv_le : d⁻¹ ≤ (k : ℚ)⁻¹ := inv_anti₀ hk_pos hk_le_d
            refine monomial_mem_weightedIdealGT u v z ?_
            nlinarith [Nat.cast_nonneg (α := ℚ) i, Nat.cast_nonneg (α := ℚ) j]
          rw [hspan] at hNg; exact hle_gt (hNg (taylorRemainder hdim hspan g Ng).2)
        have hhk_eq : h_k = ∑ s ∈ Pg.support.filter (fun s ↦ s 2 = 0 ∧ s 0 + s 1 = k),
            Pg.coeff s * (u ^ s 0 * v ^ s 1 * z ^ s 2) := by
          let f_idx : Fin (k + 1) → (Fin 3 →₀ ℕ) :=
            fun j ↦ Finsupp.single 0 (k - j.1) + Finsupp.single 1 j.1
          have hf_inj : Function.Injective f_idx := fun j1 j2 h12 ↦ by
            ext; have := congrArg (fun t : Fin 3 →₀ ℕ ↦ t 1) h12; simpa [f_idx] using this
          dsimp only [h_k, r_k]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j : Fin (k + 1) ↦ f_idx j ∈ Pg.support)]
          have hzero_rest : ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ f_idx j ∉ Pg.support),
              Pg.coeff (f_idx j) * u ^ (k - j.1) * v ^ j.1 = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            rw [notMem_support_iff.mp (Finset.mem_filter.mp hj).2, zero_mul, zero_mul]
          rw [hzero_rest, add_zero]
          refine Finset.sum_bij (fun j _ ↦ f_idx j) ?_ ?_ ?_ ?_
          · intro j hj
            refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, ?_, ?_⟩
            · simp [f_idx]
            · simp [f_idx]; omega
          · intro j1 _ j2 _ h12; exact hf_inj h12
          · intro s hs
            have hsf := Finset.mem_filter.mp hs
            refine ⟨⟨s 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · convert hsf.1 using 1; ext i; fin_cases i <;> simp [f_idx] <;> omega
            · ext i; fin_cases i <;> simp [f_idx] <;> omega
          · intro j _
            have h0 : f_idx j 0 = k - j.1 := by simp [f_idx]
            have h1 : f_idx j 1 = j.1 := by simp [f_idx]
            have h2 : f_idx j 2 = 0 := by simp [f_idx]
            rw [h0, h1, h2, pow_zero, mul_one, mul_assoc]
        have hsub_Pg : eval (paramTuple u v z) Pg - h_k =
            ∑ s ∈ Pg.support.filter (fun s ↦ ¬(s 2 = 0 ∧ s 0 + s 1 = k)),
              Pg.coeff s * (u ^ s 0 * v ^ s 1 * z ^ s 2) := by
          conv_lhs => rw [Pg.as_sum, map_sum,
            ← Finset.sum_filter_add_sum_filter_not Pg.support (fun s ↦ s 2 = 0 ∧ s 0 + s 1 = k)]
          have h1 : ∑ s ∈ Pg.support.filter (fun s ↦ s 2 = 0 ∧ s 0 + s 1 = k),
              eval (paramTuple u v z) (monomial s (Pg.coeff s)) = h_k := by
            rw [hhk_eq]; refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
              paramTuple_zero, paramTuple_one, paramTuple_two]
          rw [h1, add_sub_cancel_left]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
            paramTuple_zero, paramTuple_one, paramTuple_two]
        rw [show g - h_k =
            (eval (paramTuple u v z) Pg - h_k) + (taylorRemainder hdim hspan g Ng).1 by
          have := sub_eval_taylorPoly_eq_remainder hdim hspan g Ng; linear_combination this]
        refine add_mem ?_ hrem
        rw [hsub_Pg]; refine Ideal.sum_mem _ fun s hs ↦ ?_
        have hsf := Finset.mem_filter.mp hs
        have hcs : taylorCoeff hdim hspan g s ≠ 0 := fun h0 ↦ by
          apply mem_support_iff.mp hsf.1; rw [coeff_taylorPoly]; split_ifs <;> simp [h0]
        have hdeg2 := hg_deg2 s hcs
        refine Ideal.mul_mem_left _ _ (monomial_mem_weightedIdealGT u v z ?_)
        by_cases hs2 : s 2 = 0
        · have hne_k : s 0 + s 1 ≠ k := fun heq ↦ hsf.2 ⟨hs2, heq⟩
          have hgt_k : (k : ℚ) < ((s 0 + s 1 : ℕ) : ℚ) := by
            by_cases hle_d : ((s 0 + s 1 : ℕ) : ℚ) ≤ d
            · have hge_k : k ≤ s 0 + s 1 := hmin s (Finset.mem_filter.mpr ⟨hsf.1, hs2, hle_d⟩)
              exact_mod_cast lt_of_le_of_ne hge_k (Ne.symm hne_k)
            · push Not at hle_d; linarith
          rw [hs2, Nat.cast_zero, add_zero, ← add_mul, ← Nat.cast_add, ← div_eq_mul_inv]
          exact (one_lt_div hk_pos).mpr hgt_k
        · by_cases hs2_ge2 : 2 ≤ s 2
          · have : (2 : ℚ) ≤ (s 2 : ℚ) := by exact_mod_cast hs2_ge2
            have : 0 ≤ (s 0 : ℚ) * (k : ℚ)⁻¹ := mul_nonneg (Nat.cast_nonneg _) hk_inv.le
            have : 0 ≤ (s 1 : ℚ) * (k : ℚ)⁻¹ := mul_nonneg (Nat.cast_nonneg _) hk_inv.le
            linarith
          · have hs2_eq1 : s 2 = 1 := by omega
            have h01 : 1 ≤ s 0 + s 1 := by omega
            have hpos_t : 0 < ((s 0 : ℚ) + (s 1 : ℚ)) * (k : ℚ)⁻¹ := by
              rw [← Nat.cast_add]; exact mul_pos (Nat.cast_pos.mpr (by omega)) hk_inv
            rw [hs2_eq1, Nat.cast_one]; linarith
      have hf_k : f ∈ weightedIdeal u v z (k : ℚ)⁻¹ (k : ℚ)⁻¹ m :=
        (le_deltaInv_iff_mem_weightedIdeal hdim hspan f m hk_pos).mp
          (by rw [hδ, WithTop.coe_le_coe]; exact hk_le_d)
      obtain ⟨hspan_hk, hf_hk, hwin_hk⟩ :=
        weightedInitialForm_param_change_sum hdim hspan (by omega : 1 ≤ k) r_k Finset.univ hf_k
      obtain ⟨hf1_k, hwin1_k⟩ := hwin1_pure (k : ℚ) hk_pos hk_lt_d'
      have hgt_hk : z1 - (z + h_k) ∈ weightedIdealGT u v (z + h_k) (k : ℚ)⁻¹ (k : ℚ)⁻¹ 1 := by
        have heq_gt : weightedIdealGT u v (z + h_k) (k : ℚ)⁻¹ (k : ℚ)⁻¹ 1 =
            weightedIdealGT u v z (k : ℚ)⁻¹ (k : ℚ)⁻¹ 1 := by
          have hiter : ∀ s : Finset (Fin (k + 1)),
              weightedIdealGT u v (z + ∑ j ∈ s, r_k j * u ^ (k - j.1) * v ^ j.1)
                (k : ℚ)⁻¹ (k : ℚ)⁻¹ 1 = weightedIdealGT u v z (k : ℚ)⁻¹ (k : ℚ)⁻¹ 1 := fun s ↦ by
            induction s using Finset.induction_on with
            | empty => simp
            | insert j s hjs ih =>
              rw [Finset.sum_insert hjs,
                show z + (r_k j * u ^ (k - j.1) * v ^ j.1 +
                    ∑ t ∈ s, r_k t * u ^ (k - t.1) * v ^ t.1) =
                  (z + ∑ t ∈ s, r_k t * u ^ (k - t.1) * v ^ t.1) +
                    r_k j * u ^ (k - j.1) * v ^ j.1 by ring]
              have hkj : k - j.1 + j.1 = k := Nat.sub_add_cancel (Nat.le_of_lt_succ j.2)
              have hwj : ((k - j.1 : ℕ) : ℚ) * (k : ℚ)⁻¹ + (j.1 : ℚ) * (k : ℚ)⁻¹ = 1 := by
                rw [← add_mul, ← Nat.cast_add, hkj, mul_inv_cancel₀ hk_pos.ne']
              rw [weightedIdealGT_param_change_z hwj, ih]
          exact hiter Finset.univ
        rw [heq_gt, hz1_eq, show z + g - (z + h_k) = g - h_k by ring]; exact hgk_gt
      have hwin_eq1 := (weightedInitialForm_eq_of_sub_mem_gt hdim hspan_hk hspan1 hk_inv hk_inv
        hgt_hk hf_hk).2 hf1_k
      let P_k : MvPolynomial (Fin 2) (ResidueField S) :=
        ∑ j : Fin (k + 1), C (residue S (r_k j)) * X 0 ^ (k - j.1) * X 1 ^ j.1
      have hPk_hom : P_k.IsHomogeneous k := by
        refine IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
        have hkj : k - j.1 + j.1 = k := Nat.sub_add_cancel (Nat.le_of_lt_succ j.2)
        have h1 := (isHomogeneous_C (Fin 2) (residue S (r_k j))).mul
          (((isHomogeneous_X (ResidueField S) (0 : Fin 2)).pow (k - j.1)).mul
            ((isHomogeneous_X (ResidueField S) (1 : Fin 2)).pow j.1))
        simpa [mul_assoc, hkj] using h1
      have hrenPk : rename Fin.castSucc P_k =
          ∑ j : Fin (k + 1), C (residue S (r_k j)) * X 0 ^ (k - j.1) * X 1 ^ j.1 := by
        dsimp only [P_k]; rw [map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by simp [map_mul, map_pow, rename_X]
      have hwin_orig_eq : weightedInitialForm hdim hspan hk_inv hk_inv m hf_k =
          C (taylorCoeff hdim hspan1 f (Finsupp.single 2 m)) *
            (X 2 + rename Fin.castSucc P_k) ^ m := by
        have h1 : aeval ![X 0, X 1, X 2 - rename Fin.castSucc P_k]
            (weightedInitialForm hdim hspan hk_inv hk_inv m hf_k) =
            C (taylorCoeff hdim hspan1 f (Finsupp.single 2 m)) * X 2 ^ m := by
          rw [hrenPk, ← hwin_hk, ← hwin_eq1, hwin1_k]
        have hinv_a : aeval ![X 0, X 1, X 2 + rename Fin.castSucc P_k]
            (aeval ![X 0, X 1, X 2 - rename Fin.castSucc P_k]
              (weightedInitialForm hdim hspan hk_inv hk_inv m hf_k)) =
            weightedInitialForm hdim hspan hk_inv hk_inv m hf_k := by
          rw [← AlgHom.comp_apply]
          have hcomp : (aeval ![X 0, X 1, X 2 + rename Fin.castSucc P_k]).comp
              (aeval ![X 0, X 1, X 2 - rename Fin.castSucc P_k]) = AlgHom.id _ _ := by
            apply MvPolynomial.algHom_ext; intro i; fin_cases i
            · simp
            · simp
            · rw [AlgHom.comp_apply, AlgHom.id_apply, aeval_X]
              change (aeval ![X 0, X 1, X 2 + rename Fin.castSucc P_k])
                  (X 2 - rename Fin.castSucc P_k) = X 2
              rw [map_sub, aeval_X]
              change (X 2 + rename Fin.castSucc P_k) -
                (aeval ![X 0, X 1, X 2 + rename Fin.castSucc P_k]) (rename Fin.castSucc P_k) = X 2
              rw [show (aeval ![X 0, X 1, X 2 + rename Fin.castSucc P_k])
                  (rename Fin.castSucc P_k) = rename Fin.castSucc P_k by
                  rw [← AlgHom.comp_apply]
                  have : (aeval ![X 0, X 1, X 2 + rename Fin.castSucc P_k]).comp
                      (rename Fin.castSucc) = rename Fin.castSucc := by
                    apply MvPolynomial.algHom_ext; intro t; fin_cases t <;> simp
                  rw [this]]
              ring
          rw [hcomp, AlgHom.id_apply]
        rw [← hinv_a, h1]
        simp [map_mul, map_pow, algebraMap_eq]
      by_cases hk_eq_d : (k : ℚ) = d
      · have hδ_k : deltaInv hdim hspan f m = ((k : ℚ) : WithTop ℚ) := by rw [hδ, hk_eq_d]
        exact hnd ⟨k, by omega, hδ_k, P_k, taylorCoeff hdim hspan1 f (Finsupp.single 2 m),
          hPk_hom, by convert hwin_orig_eq⟩
      · have hk_lt_d : (k : ℚ) < d := lt_of_le_of_ne hk_le_d hk_eq_d
        have hwin_z_pure :
            weightedInitialForm hdim hspan hk_inv hk_inv m hf_k = C c0 * X 2 ^ m := by
          have hf_d : f ∈ weightedIdeal u v z d⁻¹ d⁻¹ m :=
            (le_deltaInv_iff_mem_weightedIdeal hdim hspan f m hd_pos).mp (le_of_eq hδ.symm)
          have hd_inv : 0 < d⁻¹ := inv_pos.mpr hd_pos
          have hlt_inv : d⁻¹ < (k : ℚ)⁻¹ := inv_strictAnti₀ hk_pos hk_lt_d
          ext s; rw [coeff_weightedInitialForm]
          have hmon : (C c0 * (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m).coeff s =
              if Finsupp.single 2 m = s then c0 else 0 := by
            rw [show C c0 * (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m =
                monomial (Finsupp.single 2 m) c0 by rw [monomial_eq]; simp,
              coeff_monomial]
          rw [hmon]
          split_ifs with hws hse hse
          · subst hse; rfl
          · by_contra hcs
            have hge' := (mem_weightedIdeal_iff_taylorCoeff hdim hspan hd_inv hd_inv (m : ℚ) f).mp
              hf_d s hcs
            rw [monomialWeight_def] at hws hge'
            have h01 : 0 < (s 0 : ℚ) + (s 1 : ℚ) := by
              by_contra h0; push Not at h0
              have hs0 : s 0 = 0 := Nat.cast_eq_zero (R := ℚ).mp (by
                linarith [Nat.cast_nonneg (α := ℚ) (s 0), Nat.cast_nonneg (α := ℚ) (s 1)])
              have hs1 : s 1 = 0 := Nat.cast_eq_zero (R := ℚ).mp (by
                linarith [Nat.cast_nonneg (α := ℚ) (s 0), Nat.cast_nonneg (α := ℚ) (s 1)])
              have hs2 : s 2 = m := by
                rw [hs0, hs1, Nat.cast_zero, zero_mul, zero_add, zero_add] at hws
                exact Nat.cast_injective hws
              apply hse; ext i; fin_cases i <;> simp [hs0, hs1, ← hs2]
            nlinarith
          · subst hse; exfalso; apply hws; rw [monomialWeight_def]; simp
          · rfl
        have hpoly_eq : C c0 * (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m =
            C (taylorCoeff hdim hspan1 f (Finsupp.single 2 m)) *
              (X 2 + rename Fin.castSucc P_k) ^ m := hwin_z_pure.symm.trans hwin_orig_eq
        have hc1_ne : taylorCoeff hdim hspan1 f (Finsupp.single 2 m) ≠ 0 := fun h0 ↦ by
          rw [h0, map_zero, zero_mul] at hpoly_eq
          have := congrArg (fun p ↦ p.coeff (Finsupp.single 2 m)) hpoly_eq
          rw [show C c0 * (X 2 : MvPolynomial (Fin 3) (ResidueField S)) ^ m =
              monomial (Finsupp.single 2 m) c0 by rw [monomial_eq]; simp,
            coeff_monomial] at this
          simp only [↓reduceIte, AddMonoidAlgebra.coeff_zero] at this
          exact hc_ne this
        let ev0 : MvPolynomial (Fin 3) (ResidueField S) →ₐ[ResidueField S]
            MvPolynomial (Fin 2) (ResidueField S) := aeval ![X 0, X 1, 0]
        have hev_eq := congrArg ev0 hpoly_eq
        have hev_ren : ev0 (rename Fin.castSucc P_k) = P_k := by
          rw [← AlgHom.comp_apply]
          have hcomp : ev0.comp (rename Fin.castSucc) = AlgHom.id _ _ := by
            apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [ev0]
          rw [hcomp, AlgHom.id_apply]
        simp only [map_mul, map_pow, map_add, aeval_C, algebraMap_eq, aeval_X,
          Matrix.cons_val, ev0, zero_pow (by omega : m ≠ 0), mul_zero, zero_add] at hev_eq
        rw [show aeval ![X 0, X 1, (0 : MvPolynomial (Fin 2) (ResidueField S))]
          (rename Fin.castSucc P_k) = P_k from hev_ren] at hev_eq
        have hPk0 : P_k = 0 := by
          have h1 := (mul_eq_zero.mp hev_eq.symm).resolve_left (fun hC ↦
            hc1_ne (MvPolynomial.C_injective (Fin 2) (ResidueField S) (by simpa using hC)))
          exact eq_zero_of_pow_eq_zero h1
        let j_min : Fin (k + 1) := ⟨s_min 1, by omega⟩
        let t_min : Fin 2 →₀ ℕ := Finsupp.single 0 (k - j_min.1) + Finsupp.single 1 j_min.1
        have hcoeff_Pk : P_k.coeff t_min = residue S (r_k j_min) := by
          have hmon (j : Fin (k + 1)) : C (residue S (r_k j)) *
              (X 0 : MvPolynomial (Fin 2) (ResidueField S)) ^ (k - j.1) * X 1 ^ j.1 =
              monomial (Finsupp.single 0 (k - j.1) + Finsupp.single 1 j.1) (residue S (r_k j)) := by
            rw [monomial_eq, Finsupp.prod_add_index' (fun _ ↦ pow_zero _)
              (fun _ _ _ ↦ pow_add _ _ _)]; simp [mul_assoc]
          dsimp only [P_k]; rw [coeff_sum, Finset.sum_eq_single j_min]
          · rw [hmon j_min, coeff_monomial]; simp [t_min]
          · intro j _ hne; rw [hmon j, coeff_monomial]
            have hne_t : Finsupp.single (0 : Fin 2) (k - j.1) + Finsupp.single 1 j.1 ≠ t_min :=
              fun heq ↦ hne (by
                ext; have := congrArg (fun t : Fin 2 →₀ ℕ ↦ t 1) heq; simpa [t_min] using this)
            simp only [hne_t, ↓reduceIte]
          · intro h; exact absurd (Finset.mem_univ j_min) h
        have h0 : residue S (r_k j_min) = 0 := by rw [← hcoeff_Pk, hPk0]; simp
        have hs_eq : Finsupp.single (0 : Fin 3) (k - j_min.1) +
            Finsupp.single 1 j_min.1 = s_min := by
          ext i; fin_cases i
          · simp [j_min, k]
          · simp [j_min]
          · simp [hs_min_f.2.1]
        have hdeg_lt : s_min 0 + s_min 1 + s_min 2 < Ng := by
          by_contra hge; apply mem_support_iff.mp hs_min_f.1
          rw [coeff_taylorPoly]; simp [hge]
        have hr_val : residue S (r_k j_min) = taylorCoeff hdim hspan g s_min := by
          dsimp only [r_k]; rw [hs_eq, coeff_taylorPoly]; simp [hdeg_lt, residue_residueSection]
        exact hcs_min (hr_val.symm.trans h0)

end AxisAndDeltaMaximality
end
end AlgebraicGeometry
