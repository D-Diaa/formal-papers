module

public import PaperLib.AlgebraicGeometry.ModuliCurveK3.CanonicalAspect

/-!
# Crossing-Adapted Bases and Bilinear Order Invariants

This file provides two technical ingredients for `LimitPetri`:

* `AlgebraicGeometry.EllipticChainSpec.exists_crossing_adapted_basis`: for any finite-dimensional
  subspace `U ≤ L(D)` and components `k, k' : Fin g`, produces a `K⸨T⸩`-basis of `U` that is
  simultaneously `(k, k')`-adapted, `q`-adapted on component `k`, and `p`-adapted on component
  `k'`.
* `AlgebraicGeometry.EllipticChainSpec.tensorMinOrd`, `tensorMinOrd_le_of_change`, and
  `exists_two_minimal_pairs`: minimum `P`-order invariants of a nonzero bilinear matrix relative to
  `P`-adapted bases on `E`.
-/

@[expose] public section

open TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry

namespace EllipticChainSpec

universe u

section TransvectionHelpers

/-- Elementary transvection on a `K⸨T⸩`-basis `b` of `U` replacing `b a` by
`b a - c • b b0` (`a ≠ b0`) produces another `K⸨T⸩`-basis of `U`. -/
private noncomputable def basisTransvect {K F : Type u} [Field K] [Field F]
    [Algebra (LaurentSeries K) F] {U : Submodule (LaurentSeries K) F} {n : ℕ}
    (b : Module.Basis (Fin n) (LaurentSeries K) U) {a b0 : Fin n} (hne : a ≠ b0)
    (c : LaurentSeries K) : Module.Basis (Fin n) (LaurentSeries K) U := by
  classical
  let f : Fin n → U := Function.update (⇑b) a (b a - c • b b0)
  have hli : LinearIndependent (LaurentSeries K) f := by
    rw [Fintype.linearIndependent_iff]; intro d hd
    have hexp : ∑ t : Fin n, (d t + (if t = b0 then -(d a * c) else 0)) • b t = 0 := by
      rw [← hd]
      have h1 : ∑ t : Fin n, d t • f t =
          d a • (b a - c • b b0) + ∑ t ∈ Finset.univ.erase a, d t • b t := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        congr 1
        · simp [f]
        · refine Finset.sum_congr rfl fun t ht ↦ by simp [f, Finset.ne_of_mem_erase ht]
      have h2 : ∑ t : Fin n, d t • b t =
          d a • b a + ∑ t ∈ Finset.univ.erase a, d t • b t :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
      simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_smul, h1, h2, smul_sub, smul_smul]
      abel
    have h0 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hexp
    have hda : d a = 0 := by
      have h1 := h0 a; simp only [hne, ↓reduceIte, add_zero] at h1; exact h1
    intro t
    have h1 := h0 t; simp only [hda, zero_mul, neg_zero, ite_self, add_zero] at h1; exact h1
  have hsp : ⊤ ≤ Submodule.span (LaurentSeries K) (Set.range f) := by
    rw [← b.span_eq, Submodule.span_le]; rintro _ ⟨t, rfl⟩
    by_cases hta : t = a
    · subst t
      have heq : b a = f a + c • f b0 := by
        simp [f, Function.update_of_ne (Ne.symm hne)]
      rw [heq]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨a, rfl⟩)
        (Submodule.smul_mem _ c (Submodule.subset_span ⟨b0, rfl⟩))
    · have : b t = f t := by simp [f, hta]
      rw [this]; exact Submodule.subset_span ⟨t, rfl⟩
  exact Module.Basis.mk hli hsp

private theorem basisTransvect_apply_self {K F : Type u} [Field K] [Field F]
    [Algebra (LaurentSeries K) F] {U : Submodule (LaurentSeries K) F} {n : ℕ}
    (b : Module.Basis (Fin n) (LaurentSeries K) U) {a b0 : Fin n} (hne : a ≠ b0)
    (c : LaurentSeries K) :
    basisTransvect b hne c a = b a - c • b b0 := by
  simp [basisTransvect]

private theorem basisTransvect_apply_ne {K F : Type u} [Field K] [Field F]
    [Algebra (LaurentSeries K) F] {U : Submodule (LaurentSeries K) F} {n : ℕ}
    (b : Module.Basis (Fin n) (LaurentSeries K) U) {a b0 t : Fin n} (hne : a ≠ b0)
    (c : LaurentSeries K) (ht : t ≠ a) :
    basisTransvect b hne c t = b t := by
  simp [basisTransvect, ht]

/-- Transvection on `K`-linearly independent vectors in `E`. -/
private theorem linearIndependent_update_sub_smul_E {K E : Type u} [Field K] [Field E]
    [Algebra K E] {n : ℕ} {u : Fin n → E}
    (hu : LinearIndependent K u) {a b0 : Fin n} (hne : a ≠ b0) (c : K) :
    LinearIndependent K (Function.update u a (u a - c • u b0)) := by
  classical
  rw [Fintype.linearIndependent_iff]; intro μ hμ
  have hexp : ∑ t : Fin n, (μ t + (if t = b0 then -(μ a * c) else 0)) • u t = 0 := by
    rw [← hμ]
    have h1 : ∑ t : Fin n, μ t • Function.update u a (u a - c • u b0) t =
        μ a • (u a - c • u b0) + ∑ t ∈ Finset.univ.erase a, μ t • u t := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun t ht ↦ by simp [Finset.ne_of_mem_erase ht]
    have h2 : ∑ t : Fin n, μ t • u t =
        μ a • u a + ∑ t ∈ Finset.univ.erase a, μ t • u t :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
    simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, neg_smul, h1, h2, smul_sub, smul_smul]
    abel
  have h0 := Fintype.linearIndependent_iff.mp hu _ hexp
  have hμa : μ a = 0 := by
    have h1 := h0 a; simp only [hne, ↓reduceIte, add_zero] at h1; exact h1
  intro t
  have h1 := h0 t; simp only [hμa, zero_mul, neg_zero, ite_self, add_zero] at h1; exact h1

end TransvectionHelpers

section CrossingBasis

variable {K E F : Type u} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
variable {hE : IsFunctionField K E} {p q : Place K E} {e g : ℕ}
variable [Field F] [Algebra (LaurentSeries K) F] {hF : IsFunctionField (LaurentSeries K) F}

/-- Leading-order cancellation of `x - T^s • (c • y)` at component `j`. -/
private theorem ordT_lead_sub_single_eq (S : EllipticChainSpec hE p q e g hF) (j : Fin g)
    {x y : F} {s : ℤ} {c : K}
    (hs : s + S.ordT j y = S.ordT j x)
    (hdiff_ne : S.lead j x - c • S.lead j y ≠ 0) :
    let z := x - HahnSeries.single s c • y
    S.ordT j z = S.ordT j x ∧ S.lead j z = S.lead j x - c • S.lead j y := by
  intro z
  have heval_z : S.eval j z = S.eval j x -
      HahnSeries.single s (algebraMap K E c) * S.eval j y := by
    dsimp only [z]
    rw [map_sub, Algebra.smul_def, map_mul, S.eval_scalar]
    congr 1; congr 1
    ext t; change algebraMap K E ((HahnSeries.single s c).coeff t) = _
    rw [HahnSeries.coeff_single, HahnSeries.coeff_single]; split_ifs <;> simp
  have hcoeff_lt : ∀ t < S.ordT j x, (S.eval j z).coeff t = 0 := by
    intro t ht
    rw [heval_z, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul]
    rw [HahnSeries.coeff_eq_zero_of_lt_order (by rwa [← S.ordT_def])]
    have hlt2 : t - s < (S.eval j y).order := by
      rw [S.ordT_def, S.ordT_def] at hs; rw [S.ordT_def] at ht; omega
    rw [HahnSeries.coeff_eq_zero_of_lt_order hlt2, mul_zero, sub_self]
  have hcoeff_eq : (S.eval j z).coeff (S.ordT j x) = S.lead j x - c • S.lead j y := by
    rw [heval_z, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul]
    have hx_lc : (S.eval j x).coeff (S.ordT j x) = S.lead j x := HahnSeries.leadingCoeff_eq.symm
    have hy_sub : S.ordT j x - s = S.ordT j y := by omega
    have hy_lc : (S.eval j y).coeff (S.ordT j y) = S.lead j y := HahnSeries.leadingCoeff_eq.symm
    rw [hx_lc, hy_sub, hy_lc, Algebra.smul_def]
  have hcz_ne : (S.eval j z).coeff (S.ordT j x) ≠ 0 := by rw [hcoeff_eq]; exact hdiff_ne
  have hz_ne : S.eval j z ≠ 0 := fun h0 ↦ hcz_ne (by rw [h0, HahnSeries.coeff_zero])
  have hord_z : S.ordT j z = S.ordT j x := by
    rw [S.ordT_def]
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hcz_ne) ?_
    by_contra hlt; push Not at hlt
    exact HahnSeries.coeff_order_eq_zero.not.mpr hz_ne (hcoeff_lt _ hlt)
  refine ⟨hord_z, ?_⟩
  rw [S.lead_def, HahnSeries.leadingCoeff_eq, ← S.ordT_def, hord_z, hcoeff_eq]

/-- When `ordT j x < s + ordT j y`, subtracting `HahnSeries.single s c • y` preserves BOTH
`ordT j` AND `lead j`. -/
private theorem ordT_lead_sub_single_gt (S : EllipticChainSpec hE p q e g hF) (j : Fin g)
    {x y : F} (hx : x ≠ 0) {s : ℤ} {c : K}
    (hs : S.ordT j x < s + S.ordT j y) :
    let z := x - HahnSeries.single s c • y
    S.ordT j z = S.ordT j x ∧ S.lead j z = S.lead j x := by
  intro z
  have heval_z : S.eval j z = S.eval j x -
      HahnSeries.single s (algebraMap K E c) * S.eval j y := by
    dsimp only [z]
    rw [map_sub, Algebra.smul_def, map_mul, S.eval_scalar]
    congr 1; congr 1
    ext t; change algebraMap K E ((HahnSeries.single s c).coeff t) = _
    rw [HahnSeries.coeff_single, HahnSeries.coeff_single]; split_ifs <;> simp
  have hcoeff_lt : ∀ t < S.ordT j x, (S.eval j z).coeff t = 0 := by
    intro t ht
    rw [heval_z, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul]
    rw [HahnSeries.coeff_eq_zero_of_lt_order (by rwa [← S.ordT_def])]
    have hlt2 : t - s < (S.eval j y).order := by
      rw [S.ordT_def, S.ordT_def] at hs; rw [S.ordT_def] at ht; omega
    rw [HahnSeries.coeff_eq_zero_of_lt_order hlt2, mul_zero, sub_self]
  have hcoeff_eq : (S.eval j z).coeff (S.ordT j x) = S.lead j x := by
    rw [heval_z, HahnSeries.coeff_sub, HahnSeries.coeff_single_mul]
    have hx_lc : (S.eval j x).coeff (S.ordT j x) = S.lead j x := HahnSeries.leadingCoeff_eq.symm
    have hlt2 : S.ordT j x - s < (S.eval j y).order := by
      rw [S.ordT_def, S.ordT_def] at hs; rw [S.ordT_def]; omega
    rw [hx_lc, HahnSeries.coeff_eq_zero_of_lt_order hlt2, mul_zero, sub_zero]
  have hcz_ne : (S.eval j z).coeff (S.ordT j x) ≠ 0 := by
    rw [hcoeff_eq]; exact S.lead_ne_zero j hx
  have hz_ne : S.eval j z ≠ 0 := fun h0 ↦ hcz_ne (by rw [h0, HahnSeries.coeff_zero])
  have hord_z : S.ordT j z = S.ordT j x := by
    rw [S.ordT_def]
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hcz_ne) ?_
    by_contra hlt; push Not at hlt
    exact HahnSeries.coeff_order_eq_zero.not.mpr hz_ne (hcoeff_lt _ hlt)
  refine ⟨hord_z, ?_⟩
  rw [S.lead_def, HahnSeries.leadingCoeff_eq, ← S.ordT_def, hord_z, hcoeff_eq]

/-- **Crossing-adapted basis**: for any `U ≤ riemannRochSpace D` and any two components
`k, k' : Fin g`, there exists a `K⸨T⸩`-basis `b` of `U` that is simultaneously `(k, k')`-adapted,
`q`-adapted on component `k`, and `p`-adapted on component `k'`. -/
theorem exists_crossing_adapted_basis (S : EllipticChainSpec hE p q e g hF) (hpq : p ≠ q)
    (D : Divisor (LaurentSeries K) F)
    (U : Submodule (LaurentSeries K) F) (hU : U ≤ riemannRochSpace D)
    [FiniteDimensional (LaurentSeries K) U] (k k' : Fin g) :
    ∃ b : Module.Basis (Fin (Module.finrank (LaurentSeries K) U)) (LaurentSeries K) U,
      (∀ a, S.ordT k (b a : F) = 0) ∧
      LinearIndependent K (fun a ↦ S.lead k (b a : F)) ∧
      LinearIndependent K (fun a ↦ S.lead k' (b a : F)) ∧
      Function.Injective (fun a ↦ q.ord (S.lead k (b a : F))) ∧
      Function.Injective (fun a ↦ p.ord (S.lead k' (b a : F))) := by
  classical
  set n := Module.finrank (LaurentSeries K) U
  have hmem_k : ∀ x : U, (x : F) ≠ 0 → S.lead k (x : F) ∈ riemannRochSpace (S.aspectDivisor D k) :=
    fun x hx ↦ S.lead_mem_aspectDivisor hpq hx (hU x.2) k
  have hmem_k' : ∀ x : U, (x : F) ≠ 0 →
      S.lead k' (x : F) ∈ riemannRochSpace (S.aspectDivisor D k') :=
    fun x hx ↦ S.lead_mem_aspectDivisor hpq hx (hU x.2) k'
  let Bq : ℤ := Divisor.degree D - S.aspectDivisor D k q
  let Bp : ℤ := Divisor.degree D - S.aspectDivisor D k' p
  have hq_le : ∀ x : U, (x : F) ≠ 0 → q.ord (S.lead k (x : F)) ≤ Bq := fun x hx ↦ by
    have h := S.vanishP_add_vanishQ_le hpq D k (S.lead_ne_zero k hx) (hmem_k x hx)
    rw [S.vanishQ_def] at h; dsimp only [Bq]; linarith
  have hp_le : ∀ x : U, (x : F) ≠ 0 → p.ord (S.lead k' (x : F)) ≤ Bp := fun x hx ↦ by
    have h := S.vanishP_add_vanishQ_le hpq D k' (S.lead_ne_zero k' hx) (hmem_k' x hx)
    rw [S.vanishP_def] at h; dsimp only [Bp]; linarith
  have hex_cancel : ∀ (P : Place K E) {u v : E} (_ : u ≠ 0) (_ : v ≠ 0), P.ord u = P.ord v →
      ∃ c : K, ∀ (_ : u - c • v ≠ 0), P.ord u < P.ord (u - c • v) := by
    intro P u v hu hv hord
    have h1 : P.degree = 1 := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hE
    have hmem : u / v ∈ P.integers := by
      rw [P.mem_integers_iff_ord_nonneg, P.ord_div hu hv, hord, sub_self]
    obtain ⟨c, hc⟩ := (P.degree_eq_one_iff_forall_exists_valuation_sub_lt_one.mp h1) _ hmem
    refine ⟨c, fun hne ↦ ?_⟩
    have hdiff_ne : u / v - algebraMap K E c ≠ 0 := fun hd ↦ hne (by
      have h2 := sub_eq_zero.mp hd
      rw [Algebra.smul_def, ← h2, div_mul_cancel₀ _ hv, sub_self])
    have hpos : 0 < P.ord (u / v - algebraMap K E c) :=
      (P.valuation_lt_one_iff_ord_pos hdiff_ne).mp hc
    have heq : u - c • v = (u / v - algebraMap K E c) * v := by
      rw [Algebra.smul_def, sub_mul, div_mul_cancel₀ _ hv]
    rw [heq, P.ord_mul hdiff_ne hv, ← hord]; linarith
  -- Phase 1: Make `q.ord (lead k (b a))` injective!
  have hphase1 : ∀ (m : ℕ) (b : Module.Basis (Fin n) (LaurentSeries K) U),
      (∀ a, S.ordT k (b a : F) = 0) →
      LinearIndependent K (fun a ↦ S.lead k (b a : F)) →
      LinearIndependent K (fun a ↦ S.lead k' (b a : F)) →
      ((n : ℤ) * Bq - ∑ a : Fin n, q.ord (S.lead k (b a : F))).toNat ≤ m →
      ∃ b₁ : Module.Basis (Fin n) (LaurentSeries K) U,
        (∀ a, S.ordT k (b₁ a : F) = 0) ∧
        LinearIndependent K (fun a ↦ S.lead k (b₁ a : F)) ∧
        LinearIndependent K (fun a ↦ S.lead k' (b₁ a : F)) ∧
        Function.Injective (fun a ↦ q.ord (S.lead k (b₁ a : F))) := by
    intro m
    induction m with
    | zero =>
      intro b hord hlk hlk' hslack
      refine ⟨b, hord, hlk, hlk', ?_⟩
      intro a₁ a₂ heq; by_contra hne
      have hstep : ∃ a b0 : Fin n, a ≠ b0 ∧
          q.ord (S.lead k (b a : F)) = q.ord (S.lead k (b b0 : F)) ∧
          S.ordT k' (b a : F) ≤ S.ordT k' (b b0 : F) := by
        rcases le_total (S.ordT k' (b a₁ : F)) (S.ordT k' (b a₂ : F)) with hle | hle
        · exact ⟨a₁, a₂, hne, heq, hle⟩
        · exact ⟨a₂, a₁, Ne.symm hne, heq.symm, hle⟩
      obtain ⟨a, b0, hab, hqeq, _⟩ := hstep
      have hba_ne : (b a : F) ≠ 0 := fun h0 ↦ b.ne_zero a (Subtype.ext h0)
      have hbb_ne : (b b0 : F) ≠ 0 := fun h0 ↦ b.ne_zero b0 (Subtype.ext h0)
      obtain ⟨c, hc⟩ := hex_cancel q (S.lead_ne_zero k hba_ne) (S.lead_ne_zero k hbb_ne) hqeq
      let b' := basisTransvect b hab (HahnSeries.single (0 : ℤ) c)
      have hdiff_k : S.lead k (b a : F) - c • S.lead k (b b0 : F) ≠ 0 := by
        have hli' := linearIndependent_update_sub_smul_E hlk hab c
        have := hli'.ne_zero a; simpa using this
      have hstep_k := S.ordT_lead_sub_single_eq k (x := (b a : F)) (y := (b b0 : F))
        (s := (0 : ℤ)) (c := c) (by rw [zero_add, hord b0, hord a]) hdiff_k
      have hba'_val : (b' a : F) = (b a : F) - HahnSeries.single (0 : ℤ) c • (b b0 : F) := by
        have h1 : b' a = b a - HahnSeries.single (0 : ℤ) c • b b0 :=
          basisTransvect_apply_self b hab (HahnSeries.single (0 : ℤ) c)
        rw [h1, Submodule.coe_sub, SetLike.val_smul]
      have hq_inc : q.ord (S.lead k (b a : F)) < q.ord (S.lead k (b' a : F)) := by
        rw [hba'_val, hstep_k.2]; exact hc hdiff_k
      have hsum_le : ∑ t : Fin n, q.ord (S.lead k (b' t : F)) ≤ (n : ℤ) * Bq := by
        calc ∑ t : Fin n, q.ord (S.lead k (b' t : F)) ≤ ∑ _t : Fin n, Bq :=
              Finset.sum_le_sum fun t _ ↦ hq_le (b' t) (fun h0 ↦ b'.ne_zero t (Subtype.ext h0))
          _ = (n : ℤ) * Bq := by simp
      have hsum_inc : ∑ t : Fin n, q.ord (S.lead k (b t : F)) <
          ∑ t : Fin n, q.ord (S.lead k (b' t : F)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have hrest : ∑ t ∈ Finset.univ.erase a, q.ord (S.lead k (b' t : F)) =
            ∑ t ∈ Finset.univ.erase a, q.ord (S.lead k (b t : F)) :=
          Finset.sum_congr rfl fun t ht ↦ by
            rw [basisTransvect_apply_ne b hab _ (Finset.ne_of_mem_erase ht)]
        rw [hrest]; linarith
      have hsum_b : ∑ t : Fin n, q.ord (S.lead k (b t : F)) ≤ (n : ℤ) * Bq := by
        calc ∑ t : Fin n, q.ord (S.lead k (b t : F)) ≤ ∑ _t : Fin n, Bq :=
              Finset.sum_le_sum fun t _ ↦ hq_le (b t) (fun h0 ↦ b.ne_zero t (Subtype.ext h0))
          _ = (n : ℤ) * Bq := by simp
      omega
    | succ m ihm =>
      intro b hord hlk hlk' hslack
      by_cases hinj : Function.Injective (fun a ↦ q.ord (S.lead k (b a : F)))
      · exact ⟨b, hord, hlk, hlk', hinj⟩
      · simp only [Function.Injective, not_forall] at hinj
        obtain ⟨a₁, a₂, heq, hne⟩ := hinj
        have hstep : ∃ a b0 : Fin n, a ≠ b0 ∧
            q.ord (S.lead k (b a : F)) = q.ord (S.lead k (b b0 : F)) ∧
            S.ordT k' (b a : F) ≤ S.ordT k' (b b0 : F) := by
          rcases le_total (S.ordT k' (b a₁ : F)) (S.ordT k' (b a₂ : F)) with hle | hle
          · exact ⟨a₁, a₂, hne, heq, hle⟩
          · exact ⟨a₂, a₁, Ne.symm hne, heq.symm, hle⟩
        obtain ⟨a, b0, hab, hqeq, hle_k'⟩ := hstep
        have hba_ne : (b a : F) ≠ 0 := fun h0 ↦ b.ne_zero a (Subtype.ext h0)
        have hbb_ne : (b b0 : F) ≠ 0 := fun h0 ↦ b.ne_zero b0 (Subtype.ext h0)
        obtain ⟨c, hc⟩ := hex_cancel q (S.lead_ne_zero k hba_ne) (S.lead_ne_zero k hbb_ne) hqeq
        let b' := basisTransvect b hab (HahnSeries.single (0 : ℤ) c)
        have hba'_val : (b' a : F) = (b a : F) - HahnSeries.single (0 : ℤ) c • (b b0 : F) := by
          have h1 : b' a = b a - HahnSeries.single (0 : ℤ) c • b b0 :=
            basisTransvect_apply_self b hab (HahnSeries.single (0 : ℤ) c)
          rw [h1, Submodule.coe_sub, SetLike.val_smul]
        have hdiff_k : S.lead k (b a : F) - c • S.lead k (b b0 : F) ≠ 0 := by
          have hli' := linearIndependent_update_sub_smul_E hlk hab c
          have := hli'.ne_zero a; simpa using this
        have hstep_k := S.ordT_lead_sub_single_eq k (x := (b a : F)) (y := (b b0 : F))
          (s := (0 : ℤ)) (c := c) (by rw [zero_add, hord b0, hord a]) hdiff_k
        have hb'_ord : ∀ t : Fin n, S.ordT k (b' t : F) = 0 := fun t ↦ by
          by_cases hta : t = a
          · subst t; rw [hba'_val, hstep_k.1, hord a]
          · rw [basisTransvect_apply_ne b hab _ hta, hord t]
        have hb'_lk : LinearIndependent K (fun t ↦ S.lead k (b' t : F)) := by
          have heq_f : (fun t ↦ S.lead k (b' t : F)) =
              Function.update (fun t ↦ S.lead k (b t : F)) a
                (S.lead k (b a : F) - c • S.lead k (b b0 : F)) := by
            ext t; by_cases hta : t = a
            · subst t; rw [Function.update_self, hba'_val]; exact hstep_k.2
            · rw [Function.update_of_ne hta, basisTransvect_apply_ne b hab _ hta]
          rw [heq_f]; exact linearIndependent_update_sub_smul_E hlk hab c
        have hb'_lk' : LinearIndependent K (fun t ↦ S.lead k' (b' t : F)) := by
          rcases lt_or_eq_of_le hle_k' with hlt_k' | heq_k'
          · have hstep_k' := S.ordT_lead_sub_single_gt k' hba_ne (y := (b b0 : F))
              (s := (0 : ℤ)) (c := c) (by rw [zero_add]; exact hlt_k')
            have heq_f : (fun t ↦ S.lead k' (b' t : F)) = (fun t ↦ S.lead k' (b t : F)) := by
              ext t; by_cases hta : t = a
              · subst t; rw [hba'_val]; exact hstep_k'.2
              · rw [basisTransvect_apply_ne b hab _ hta]
            rw [heq_f]; exact hlk'
          · have hdiff_k' : S.lead k' (b a : F) - c • S.lead k' (b b0 : F) ≠ 0 := by
              have hli' := linearIndependent_update_sub_smul_E hlk' hab c
              have := hli'.ne_zero a; simpa using this
            have hstep_k' := S.ordT_lead_sub_single_eq k' (x := (b a : F)) (y := (b b0 : F))
              (s := (0 : ℤ)) (c := c) (by rw [zero_add, heq_k']) hdiff_k'
            have heq_f : (fun t ↦ S.lead k' (b' t : F)) =
                Function.update (fun t ↦ S.lead k' (b t : F)) a
                  (S.lead k' (b a : F) - c • S.lead k' (b b0 : F)) := by
              ext t; by_cases hta : t = a
              · subst t; rw [Function.update_self, hba'_val]; exact hstep_k'.2
              · rw [Function.update_of_ne hta, basisTransvect_apply_ne b hab _ hta]
            rw [heq_f]; exact linearIndependent_update_sub_smul_E hlk' hab c
        have hsum_inc : ∑ t : Fin n, q.ord (S.lead k (b t : F)) <
            ∑ t : Fin n, q.ord (S.lead k (b' t : F)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          have hrest : ∑ t ∈ Finset.univ.erase a, q.ord (S.lead k (b' t : F)) =
              ∑ t ∈ Finset.univ.erase a, q.ord (S.lead k (b t : F)) :=
            Finset.sum_congr rfl fun t ht ↦ by
              rw [basisTransvect_apply_ne b hab _ (Finset.ne_of_mem_erase ht)]
          rw [hrest, hba'_val, hstep_k.2]; linarith [hc hdiff_k]
        have hsum_le : ∑ t : Fin n, q.ord (S.lead k (b' t : F)) ≤ (n : ℤ) * Bq := by
          calc ∑ t : Fin n, q.ord (S.lead k (b' t : F)) ≤ ∑ _t : Fin n, Bq :=
                Finset.sum_le_sum fun t _ ↦ hq_le (b' t) (fun h0 ↦ b'.ne_zero t (Subtype.ext h0))
            _ = (n : ℤ) * Bq := by simp
        exact ihm b' hb'_ord hb'_lk hb'_lk' (by omega)
  -- Phase 2: Make `p.ord (lead k' (b a))` injective while preserving ALL Phase 1 invariants!
  have hphase2 : ∀ (m : ℕ) (b : Module.Basis (Fin n) (LaurentSeries K) U),
      (∀ a, S.ordT k (b a : F) = 0) →
      LinearIndependent K (fun a ↦ S.lead k (b a : F)) →
      LinearIndependent K (fun a ↦ S.lead k' (b a : F)) →
      Function.Injective (fun a ↦ q.ord (S.lead k (b a : F))) →
      ((n : ℤ) * Bp - ∑ a : Fin n, p.ord (S.lead k' (b a : F))).toNat ≤ m →
      ∃ b₂ : Module.Basis (Fin n) (LaurentSeries K) U,
        (∀ a, S.ordT k (b₂ a : F) = 0) ∧
        LinearIndependent K (fun a ↦ S.lead k (b₂ a : F)) ∧
        LinearIndependent K (fun a ↦ S.lead k' (b₂ a : F)) ∧
        Function.Injective (fun a ↦ q.ord (S.lead k (b₂ a : F))) ∧
        Function.Injective (fun a ↦ p.ord (S.lead k' (b₂ a : F))) := by
    intro m
    induction m with
    | zero =>
      intro b hord hlk hlk' hqinj hslack
      refine ⟨b, hord, hlk, hlk', hqinj, ?_⟩
      intro a₁ a₂ heq; by_contra hne
      have hstep : ∃ a b0 : Fin n, a ≠ b0 ∧
          p.ord (S.lead k' (b a : F)) = p.ord (S.lead k' (b b0 : F)) ∧
          (S.ordT k' (b b0 : F) < S.ordT k' (b a : F) ∨
            (S.ordT k' (b a : F) = S.ordT k' (b b0 : F) ∧
              q.ord (S.lead k (b a : F)) < q.ord (S.lead k (b b0 : F)))) := by
        rcases lt_trichotomy (S.ordT k' (b a₁ : F)) (S.ordT k' (b a₂ : F)) with hlt | heqt | hgt
        · exact ⟨a₂, a₁, Ne.symm hne, heq.symm, Or.inl hlt⟩
        · have hqne : q.ord (S.lead k (b a₁ : F)) ≠ q.ord (S.lead k (b a₂ : F)) :=
            fun h ↦ hne (hqinj h)
          rcases lt_or_gt_of_ne hqne with hqlt | hqgt
          · exact ⟨a₁, a₂, hne, heq, Or.inr ⟨heqt, hqlt⟩⟩
          · exact ⟨a₂, a₁, Ne.symm hne, heq.symm, Or.inr ⟨heqt.symm, hqgt⟩⟩
        · exact ⟨a₁, a₂, hne, heq, Or.inl hgt⟩
      obtain ⟨a, b0, hab, hpeq, _⟩ := hstep
      have hba_ne : (b a : F) ≠ 0 := fun h0 ↦ b.ne_zero a (Subtype.ext h0)
      have hbb_ne : (b b0 : F) ≠ 0 := fun h0 ↦ b.ne_zero b0 (Subtype.ext h0)
      let s : ℤ := S.ordT k' (b a : F) - S.ordT k' (b b0 : F)
      obtain ⟨c, hc⟩ := hex_cancel p (S.lead_ne_zero k' hba_ne) (S.lead_ne_zero k' hbb_ne) hpeq
      let b' := basisTransvect b hab (HahnSeries.single s c)
      have hba'_val : (b' a : F) = (b a : F) - HahnSeries.single s c • (b b0 : F) := by
        have h1 : b' a = b a - HahnSeries.single s c • b b0 :=
          basisTransvect_apply_self b hab (HahnSeries.single s c)
        rw [h1, Submodule.coe_sub, SetLike.val_smul]
      have hdiff_k' : S.lead k' (b a : F) - c • S.lead k' (b b0 : F) ≠ 0 := by
        have hli' := linearIndependent_update_sub_smul_E hlk' hab c
        have := hli'.ne_zero a; simpa using this
      have hstep_k' := S.ordT_lead_sub_single_eq k' (x := (b a : F)) (y := (b b0 : F))
        (s := s) (c := c) (by dsimp only [s]; omega) hdiff_k'
      have hsum_inc : ∑ t : Fin n, p.ord (S.lead k' (b t : F)) <
          ∑ t : Fin n, p.ord (S.lead k' (b' t : F)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have hrest : ∑ t ∈ Finset.univ.erase a, p.ord (S.lead k' (b' t : F)) =
            ∑ t ∈ Finset.univ.erase a, p.ord (S.lead k' (b t : F)) :=
          Finset.sum_congr rfl fun t ht ↦ by
            rw [basisTransvect_apply_ne b hab _ (Finset.ne_of_mem_erase ht)]
        rw [hrest, hba'_val, hstep_k'.2]; linarith [hc hdiff_k']
      have hsum_le : ∑ t : Fin n, p.ord (S.lead k' (b' t : F)) ≤ (n : ℤ) * Bp := by
        calc ∑ t : Fin n, p.ord (S.lead k' (b' t : F)) ≤ ∑ _t : Fin n, Bp :=
              Finset.sum_le_sum fun t _ ↦ hp_le (b' t) (fun h0 ↦ b'.ne_zero t (Subtype.ext h0))
          _ = (n : ℤ) * Bp := by simp
      have hsum_b : ∑ t : Fin n, p.ord (S.lead k' (b t : F)) ≤ (n : ℤ) * Bp := by
        calc ∑ t : Fin n, p.ord (S.lead k' (b t : F)) ≤ ∑ _t : Fin n, Bp :=
              Finset.sum_le_sum fun t _ ↦ hp_le (b t) (fun h0 ↦ b.ne_zero t (Subtype.ext h0))
          _ = (n : ℤ) * Bp := by simp
      omega
    | succ m ihm =>
      intro b hord hlk hlk' hqinj hslack
      by_cases hinj : Function.Injective (fun a ↦ p.ord (S.lead k' (b a : F)))
      · exact ⟨b, hord, hlk, hlk', hqinj, hinj⟩
      · simp only [Function.Injective, not_forall] at hinj
        obtain ⟨a₁, a₂, heq, hne⟩ := hinj
        have hstep : ∃ a b0 : Fin n, a ≠ b0 ∧
            p.ord (S.lead k' (b a : F)) = p.ord (S.lead k' (b b0 : F)) ∧
            (S.ordT k' (b b0 : F) < S.ordT k' (b a : F) ∨
              (S.ordT k' (b a : F) = S.ordT k' (b b0 : F) ∧
                q.ord (S.lead k (b a : F)) < q.ord (S.lead k (b b0 : F)))) := by
          rcases lt_trichotomy (S.ordT k' (b a₁ : F)) (S.ordT k' (b a₂ : F)) with hlt | heqt | hgt
          · exact ⟨a₂, a₁, Ne.symm hne, heq.symm, Or.inl hlt⟩
          · have hqne : q.ord (S.lead k (b a₁ : F)) ≠ q.ord (S.lead k (b a₂ : F)) :=
              fun h ↦ hne (hqinj h)
            rcases lt_or_gt_of_ne hqne with hqlt | hqgt
            · exact ⟨a₁, a₂, hne, heq, Or.inr ⟨heqt, hqlt⟩⟩
            · exact ⟨a₂, a₁, Ne.symm hne, heq.symm, Or.inr ⟨heqt.symm, hqgt⟩⟩
          · exact ⟨a₁, a₂, hne, heq, Or.inl hgt⟩
        obtain ⟨a, b0, hab, hpeq, hdir⟩ := hstep
        have hba_ne : (b a : F) ≠ 0 := fun h0 ↦ b.ne_zero a (Subtype.ext h0)
        have hbb_ne : (b b0 : F) ≠ 0 := fun h0 ↦ b.ne_zero b0 (Subtype.ext h0)
        let s : ℤ := S.ordT k' (b a : F) - S.ordT k' (b b0 : F)
        obtain ⟨c, hc⟩ := hex_cancel p (S.lead_ne_zero k' hba_ne) (S.lead_ne_zero k' hbb_ne) hpeq
        let b' := basisTransvect b hab (HahnSeries.single s c)
        have hba'_val : (b' a : F) = (b a : F) - HahnSeries.single s c • (b b0 : F) := by
          have h1 : b' a = b a - HahnSeries.single s c • b b0 :=
            basisTransvect_apply_self b hab (HahnSeries.single s c)
          rw [h1, Submodule.coe_sub, SetLike.val_smul]
        have hdiff_k' : S.lead k' (b a : F) - c • S.lead k' (b b0 : F) ≠ 0 := by
          have hli' := linearIndependent_update_sub_smul_E hlk' hab c
          have := hli'.ne_zero a; simpa using this
        have hstep_k' := S.ordT_lead_sub_single_eq k' (x := (b a : F)) (y := (b b0 : F))
          (s := s) (c := c) (by dsimp only [s]; omega) hdiff_k'
        have hb'_lk' : LinearIndependent K (fun t ↦ S.lead k' (b' t : F)) := by
          have heq_f : (fun t ↦ S.lead k' (b' t : F)) =
              Function.update (fun t ↦ S.lead k' (b t : F)) a
                (S.lead k' (b a : F) - c • S.lead k' (b b0 : F)) := by
            ext t; by_cases hta : t = a
            · subst t; rw [Function.update_self, hba'_val]; exact hstep_k'.2
            · rw [Function.update_of_ne hta, basisTransvect_apply_ne b hab _ hta]
          rw [heq_f]; exact linearIndependent_update_sub_smul_E hlk' hab c
        have hk_pres : (∀ t, S.ordT k (b' t : F) = 0) ∧
            LinearIndependent K (fun t ↦ S.lead k (b' t : F)) ∧
            (∀ t, q.ord (S.lead k (b' t : F)) = q.ord (S.lead k (b t : F))) := by
          rcases hdir with hs_pos | ⟨hs0, hqlt⟩
          · have hstep_k := S.ordT_lead_sub_single_gt k hba_ne (y := (b b0 : F)) (s := s) (c := c)
              (by rw [hord a, hord b0, add_zero]; dsimp only [s]; omega)
            have heq_f : (fun t ↦ S.lead k (b' t : F)) = (fun t ↦ S.lead k (b t : F)) := by
              ext t; by_cases hta : t = a
              · subst t; rw [hba'_val]; exact hstep_k.2
              · rw [basisTransvect_apply_ne b hab _ hta]
            refine ⟨fun t ↦ ?_, by rw [heq_f]; exact hlk, fun t ↦ congrArg q.ord (congrFun heq_f t)⟩
            by_cases hta : t = a
            · subst t; rw [hba'_val, hstep_k.1, hord a]
            · rw [basisTransvect_apply_ne b hab _ hta, hord t]
          · have hs_eq0 : s = 0 := by dsimp only [s]; omega
            have hdiff_k : S.lead k (b a : F) - c • S.lead k (b b0 : F) ≠ 0 := by
              have hli' := linearIndependent_update_sub_smul_E hlk hab c
              have := hli'.ne_zero a; simpa using this
            have hstep_k := S.ordT_lead_sub_single_eq k (x := (b a : F)) (y := (b b0 : F))
              (s := s) (c := c) (by rw [hs_eq0, zero_add, hord b0, hord a]) hdiff_k
            have heq_f : (fun t ↦ S.lead k (b' t : F)) =
                Function.update (fun t ↦ S.lead k (b t : F)) a
                  (S.lead k (b a : F) - c • S.lead k (b b0 : F)) := by
              ext t; by_cases hta : t = a
              · subst t; rw [Function.update_self, hba'_val]; exact hstep_k.2
              · rw [Function.update_of_ne hta, basisTransvect_apply_ne b hab _ hta]
            refine ⟨fun t ↦ ?_, by rw [heq_f]; exact linearIndependent_update_sub_smul_E hlk hab c,
              fun t ↦ ?_⟩
            · by_cases hta : t = a
              · subst t; rw [hba'_val, hstep_k.1, hord a]
              · rw [basisTransvect_apply_ne b hab _ hta, hord t]
            · by_cases hta : t = a
              · subst t; rw [hba'_val, hstep_k.2]
                by_cases hc0 : c = 0
                · simp [hc0]
                · have hne_term : -(c • S.lead k (b b0 : F)) ≠ 0 := by
                    rw [neg_ne_zero, Algebra.smul_def]
                    exact mul_ne_zero (fun h0 ↦ hc0 ((algebraMap K E).injective
                      (h0.trans (map_zero _).symm))) (S.lead_ne_zero k hbb_ne)
                  have hord_term : q.ord (-(c • S.lead k (b b0 : F))) =
                      q.ord (S.lead k (b b0 : F)) := by
                    rw [Place.ord_neg, Algebra.smul_def,
                      q.ord_mul (fun h0 ↦ hc0 ((algebraMap K E).injective
                        (h0.trans (map_zero _).symm))) (S.lead_ne_zero k hbb_ne),
                      q.ord_algebraMap, zero_add]
                  rw [sub_eq_add_neg, q.ord_add_eq_min_of_ord_ne (S.lead_ne_zero k hba_ne)
                    hne_term (by rw [hord_term]; exact ne_of_lt hqlt), hord_term,
                    min_eq_left hqlt.le]
              · rw [basisTransvect_apply_ne b hab _ hta]
        have hb'_qinj : Function.Injective (fun t ↦ q.ord (S.lead k (b' t : F))) := by
          intro t₁ t₂ ht; exact hqinj (by
            dsimp only at ht ⊢; rwa [hk_pres.2.2 t₁, hk_pres.2.2 t₂] at ht)
        have hsum_inc : ∑ t : Fin n, p.ord (S.lead k' (b t : F)) <
            ∑ t : Fin n, p.ord (S.lead k' (b' t : F)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          have hrest : ∑ t ∈ Finset.univ.erase a, p.ord (S.lead k' (b' t : F)) =
              ∑ t ∈ Finset.univ.erase a, p.ord (S.lead k' (b t : F)) :=
            Finset.sum_congr rfl fun t ht ↦ by
              rw [basisTransvect_apply_ne b hab _ (Finset.ne_of_mem_erase ht)]
          rw [hrest, hba'_val, hstep_k'.2]; linarith [hc hdiff_k']
        have hsum_le : ∑ t : Fin n, p.ord (S.lead k' (b' t : F)) ≤ (n : ℤ) * Bp := by
          calc ∑ t : Fin n, p.ord (S.lead k' (b' t : F)) ≤ ∑ _t : Fin n, Bp :=
                Finset.sum_le_sum fun t _ ↦ hp_le (b' t) (fun h0 ↦ b'.ne_zero t (Subtype.ext h0))
            _ = (n : ℤ) * Bp := by simp
        exact ihm b' hk_pres.1 hk_pres.2.1 hb'_lk' hb'_qinj (by omega)
  obtain ⟨b₀, hb₀_ord, hb₀_lk, hb₀_lk'⟩ := S.exists_simultaneous_adapted_basis U k k'
  obtain ⟨b₁, hb₁_ord, hb₁_lk, hb₁_lk', hb₁_qinj⟩ :=
    hphase1 _ b₀ hb₀_ord hb₀_lk hb₀_lk' le_rfl
  exact hphase2 _ b₁ hb₁_ord hb₁_lk hb₁_lk' hb₁_qinj le_rfl

end CrossingBasis

section BilinearInvariants

variable {K E : Type u} [Field K] [Field E] [Algebra K E]

/-- Minimum `P`-order among all nonzero entries `(a, b)` of a matrix `Γ : Fin r → Fin r → K`
relative to `P`-adapted families `wU, wV : Fin r → E`. -/
noncomputable def tensorMinOrd (P : Place K E) {r : ℕ} (wU wV : Fin r → E)
    (Γ : Fin r → Fin r → K) (hΓ : ∃ a b, Γ a b ≠ 0) : ℤ := by
  classical
  let supp : Finset (Fin r × Fin r) := Finset.univ.filter fun x ↦ Γ x.1 x.2 ≠ 0
  have hne : supp.Nonempty := by
    obtain ⟨a, b, hab⟩ := hΓ
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
  exact supp.inf' hne fun x ↦ P.ord (wU x.1) + P.ord (wV x.2)

/-- For every nonzero entry `(a, b)` of `Γ`, `tensorMinOrd` is bounded above by the sum of
`P`-orders of `wU a` and `wV b`. -/
theorem tensorMinOrd_le (P : Place K E) {r : ℕ} (wU wV : Fin r → E)
    (Γ : Fin r → Fin r → K) (hΓ : ∃ a b, Γ a b ≠ 0) {a b : Fin r} (hab : Γ a b ≠ 0) :
    tensorMinOrd P wU wV Γ hΓ ≤ P.ord (wU a) + P.ord (wV b) := by
  classical
  dsimp only [tensorMinOrd]
  exact Finset.inf'_le (fun x : Fin r × Fin r ↦ P.ord (wU x.1) + P.ord (wV x.2))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hab⟩)

/-- Some nonzero entry `(a, b)` of `Γ` attains `tensorMinOrd P wU wV Γ`. -/
theorem exists_eq_tensorMinOrd (P : Place K E) {r : ℕ} (wU wV : Fin r → E)
    (Γ : Fin r → Fin r → K) (hΓ : ∃ a b, Γ a b ≠ 0) :
    ∃ a b : Fin r, Γ a b ≠ 0 ∧ P.ord (wU a) + P.ord (wV b) = tensorMinOrd P wU wV Γ hΓ := by
  classical
  dsimp only [tensorMinOrd]
  set supp : Finset (Fin r × Fin r) := Finset.univ.filter fun x ↦ Γ x.1 x.2 ≠ 0
  have hne : supp.Nonempty := by
    obtain ⟨a, b, hab⟩ := hΓ
    exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
  obtain ⟨⟨a, b⟩, hmem, heq⟩ :=
    Finset.exists_mem_eq_inf' hne (fun x : Fin r × Fin r ↦ P.ord (wU x.1) + P.ord (wV x.2))
  exact ⟨a, b, (Finset.mem_filter.mp hmem).2, heq.symm⟩

/-- Change-of-basis monotonicity for `tensorMinOrd` between `P`-adapted bases. -/
theorem tensorMinOrd_le_of_change (P : Place K E) {r : ℕ}
    {wU wU' wV wV' : Fin r → E} {A B Γ Γ' : Fin r → Fin r → K}
    (hwU'_ne : ∀ a, wU' a ≠ 0) (hwU'_inj : Function.Injective (fun a ↦ P.ord (wU' a)))
    (hwV'_ne : ∀ b, wV' b ≠ 0) (hwV'_inj : Function.Injective (fun b ↦ P.ord (wV' b)))
    (hA : ∀ a, wU a = ∑ a' : Fin r, A a a' • wU' a')
    (hB : ∀ b, wV b = ∑ b' : Fin r, B b b' • wV' b')
    (hΓ : ∃ a b, Γ a b ≠ 0) (hΓ' : ∃ a b, Γ' a b ≠ 0)
    (hch : ∀ a' b', Γ' a' b' = ∑ a : Fin r, ∑ b : Fin r, Γ a b * A a a' * B b b') :
    tensorMinOrd P wU wV Γ hΓ ≤ tensorMinOrd P wU' wV' Γ' hΓ' := by
  classical
  obtain ⟨a', b', hne', heq'⟩ := exists_eq_tensorMinOrd P wU' wV' Γ' hΓ'
  rw [hch a' b'] at hne'
  have hex : ∃ a b : Fin r, Γ a b * A a a' * B b b' ≠ 0 := by
    by_contra h0; push Not at h0
    exact hne' (Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ h0 a b)
  obtain ⟨a, b, hab⟩ := hex
  have hΓab : Γ a b ≠ 0 := fun h0 ↦ hab (by simp [h0])
  have hAa : A a a' ≠ 0 := fun h0 ↦ hab (by simp [h0])
  have hBb : B b b' ≠ 0 := fun h0 ↦ hab (by simp [h0])
  have hordU : P.ord (wU a) ≤ P.ord (wU' a') := by
    rw [hA a]
    have h1 := ord_sum_eq_inf_of_place_adapted P hwU'_ne hwU'_inj ⟨a', hAa⟩
    rw [h1.2]
    exact Finset.inf'_le (fun t ↦ P.ord (wU' t)) (Finset.mem_filter.mpr ⟨Finset.mem_univ a', hAa⟩)
  have hordV : P.ord (wV b) ≤ P.ord (wV' b') := by
    rw [hB b]
    have h1 := ord_sum_eq_inf_of_place_adapted P hwV'_ne hwV'_inj ⟨b', hBb⟩
    rw [h1.2]
    exact Finset.inf'_le (fun t ↦ P.ord (wV' t)) (Finset.mem_filter.mpr ⟨Finset.mem_univ b', hBb⟩)
  have hle := tensorMinOrd_le P wU wV Γ hΓ hΓab
  rw [← heq']; linarith

/-- If `∑ a, ∑ b, Γ a b • (wU a * wV b) = 0` with `wU, wV` `P`-adapted and `Γ ≠ 0`, then
`tensorMinOrd P wU wV Γ` is attained by two pairs `(a₁, b₁)` and `(a₂, b₂)` with `a₁ ≠ a₂` and
`b₁ ≠ b₂`. -/
theorem exists_two_minimal_pairs (P : Place K E) {r : ℕ} {wU wV : Fin r → E}
    (hwU_ne : ∀ a, wU a ≠ 0) (hwU_inj : Function.Injective (fun a ↦ P.ord (wU a)))
    (hwV_ne : ∀ b, wV b ≠ 0) (hwV_inj : Function.Injective (fun b ↦ P.ord (wV b)))
    {Γ : Fin r → Fin r → K} (hΓ : ∃ a b, Γ a b ≠ 0)
    (hsum0 : ∑ a : Fin r, ∑ b : Fin r, Γ a b • (wU a * wV b) = 0) :
    ∃ a₁ b₁ a₂ b₂ : Fin r,
      a₁ ≠ a₂ ∧ b₁ ≠ b₂ ∧ Γ a₁ b₁ ≠ 0 ∧ Γ a₂ b₂ ≠ 0 ∧
      P.ord (wU a₁) + P.ord (wV b₁) = tensorMinOrd P wU wV Γ hΓ ∧
      P.ord (wU a₂) + P.ord (wV b₂) = tensorMinOrd P wU wV Γ hΓ := by
  classical
  obtain ⟨a₁, b₁, hΓ₁, hmin₁⟩ := exists_eq_tensorMinOrd P wU wV Γ hΓ
  set m := tensorMinOrd P wU wV Γ hΓ
  have hsecond : ∃ x : Fin r × Fin r, x ≠ (a₁, b₁) ∧ Γ x.1 x.2 ≠ 0 ∧
      P.ord (wU x.1) + P.ord (wV x.2) = m := by
    by_contra hno; push Not at hno
    let f : Fin r × Fin r → E := fun x ↦ Γ x.1 x.2 • (wU x.1 * wV x.2)
    have hsum_prod : ∑ x : Fin r × Fin r, f x = 0 := by
      rw [Fintype.sum_prod_type]; exact hsum0
    have hterm1_ne : f (a₁, b₁) ≠ 0 := by
      dsimp only [f]; rw [Algebra.smul_def]
      exact mul_ne_zero (fun h0 ↦ hΓ₁ ((algebraMap K E).injective (h0.trans (map_zero _).symm)))
        (mul_ne_zero (hwU_ne a₁) (hwV_ne b₁))
    have hterm1_ord : P.ord (f (a₁, b₁)) = m := by
      dsimp only [f]; rw [Algebra.smul_def,
        P.ord_mul (fun h0 ↦ hΓ₁ ((algebraMap K E).injective (h0.trans (map_zero _).symm)))
          (mul_ne_zero (hwU_ne a₁) (hwV_ne b₁)),
        P.ord_algebraMap, zero_add, P.ord_mul (hwU_ne a₁) (hwV_ne b₁), hmin₁]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (a₁, b₁))] at hsum_prod
    have hrest_ne : ∑ x ∈ Finset.univ.erase (a₁, b₁), f x ≠ 0 := fun h0 ↦
      hterm1_ne (by rwa [h0, add_zero] at hsum_prod)
    have hrest_gt : m + 1 ≤ P.ord (∑ x ∈ Finset.univ.erase (a₁, b₁), f x) := by
      refine le_ord_finset_sum P (fun x hx hfx ↦ ?_) hrest_ne
      have hΓx : Γ x.1 x.2 ≠ 0 := fun h0 ↦ hfx (by simp [f, h0])
      have hle := tensorMinOrd_le P wU wV Γ hΓ hΓx
      have hne_m := hno x (Finset.ne_of_mem_erase hx) hΓx
      have hord_x : P.ord (f x) = P.ord (wU x.1) + P.ord (wV x.2) := by
        dsimp only [f]; rw [Algebra.smul_def,
          P.ord_mul (fun h0 ↦ hΓx ((algebraMap K E).injective (h0.trans (map_zero _).symm)))
            (mul_ne_zero (hwU_ne x.1) (hwV_ne x.2)),
          P.ord_algebraMap, zero_add, P.ord_mul (hwU_ne x.1) (hwV_ne x.2)]
      omega
    have heq_neg : f (a₁, b₁) = -(∑ x ∈ Finset.univ.erase (a₁, b₁), f x) :=
      eq_neg_of_add_eq_zero_left hsum_prod
    have hord_eq : P.ord (f (a₁, b₁)) = P.ord (∑ x ∈ Finset.univ.erase (a₁, b₁), f x) := by
      rw [heq_neg, Place.ord_neg]
    omega
  obtain ⟨⟨a₂, b₂⟩, hne_pair, hΓ₂, hmin₂⟩ := hsecond
  have ha_ne : a₁ ≠ a₂ := fun ha ↦ by
    subst ha
    have hb : b₁ = b₂ := hwV_inj (by linarith)
    exact hne_pair (Prod.ext rfl hb.symm)
  have hb_ne : b₁ ≠ b₂ := fun hb ↦ by
    subst hb
    have ha : a₁ = a₂ := hwU_inj (by linarith)
    exact hne_pair (Prod.ext ha.symm rfl)
  exact ⟨a₁, b₁, a₂, b₂, ha_ne, hb_ne, hΓ₁, hΓ₂, hmin₁, hmin₂⟩

end BilinearInvariants

end EllipticChainSpec

end AlgebraicGeometry
