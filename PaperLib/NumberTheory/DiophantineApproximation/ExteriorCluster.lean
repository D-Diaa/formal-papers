module

public import PaperLib.NumberTheory.DiophantineApproximation.ExteriorFlag

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Exterior Cluster Flag Theorem

Constructs the Galois-descended exterior cluster flag (`exists_exterior_cluster_flag`) from the
greedy exact-infimum successive minima basis, giving a `K`-rational subspace `V` (`x ∈ V`,
`1 ≤ finrank K V ≤ n - 1`), its exterior hyperplane `H ≤ K^N`, an adapted `K`-basis `e` of
`K^N`, and monotone numbers `ν : Fin N → ℝ` with uniform Steinitz lower bounds on all extensions.
-/

public noncomputable section

open Finset Function Module Set Set.powersetCard Submodule TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators Matrix NumberField

namespace NumberField

/-- Constant in the Steinitz exterior lower bound. -/
private def extSteinitzConst (n q : ℕ) : ℝ :=
  (((extDim n q).factorial : ℝ) *
    ((q.factorial : ℝ) * (3 / 2 : ℝ) ^ q) ^ (extDim n q - 1) *
    absMinkowskiConst n ^ (n - 1).choose (q - 1))⁻¹

/-- Cluster ratio threshold for Galois descent in the `q`-th exterior power. -/
private def extClusterRatio (n q : ℕ) : ℝ :=
  ((q.factorial : ℝ) * (3 / 2 : ℝ) ^ q) / extSteinitzConst n q + 1

/-- Uniform exterior cluster constant `c_cl(n, q)`. -/
def extClusterLowerConst (n q : ℕ) : ℝ :=
  extSteinitzConst n q / extClusterRatio n q ^ extDim n q

private theorem extSteinitzConst_pos (n q : ℕ) : 0 < extSteinitzConst n q := by
  have h1 : 0 < absMinkowskiConst n := absMinkowskiConst_pos n
  have h2 : (0 : ℝ) < ((extDim n q).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have h3 : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  dsimp only [extSteinitzConst]
  positivity

private theorem one_lt_extClusterRatio (n q : ℕ) : 1 < extClusterRatio n q := by
  have h1 := extSteinitzConst_pos n q
  have h2 : (0 : ℝ) < (q.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hpos : 0 < ((q.factorial : ℝ) * (3 / 2 : ℝ) ^ q) / extSteinitzConst n q := by positivity
  dsimp only [extClusterRatio]
  linarith

theorem extClusterLowerConst_pos (n q : ℕ) : 0 < extClusterLowerConst n q := by
  have h1 := extSteinitzConst_pos n q
  have h2 : 0 < extClusterRatio n q := zero_lt_one.trans (one_lt_extClusterRatio n q)
  dsimp only [extClusterLowerConst]
  positivity

@[simp]
theorem extClusterLowerConst_ne_zero (n q : ℕ) : extClusterLowerConst n q ≠ 0 :=
  (extClusterLowerConst_pos n q).ne'

/-- Existence of a small-height vector forces `S.Nonempty`. -/
private theorem placeSet_nonempty_of_twistedHeight_lt_one {K : Type*} [Field K] [NumberField K]
    {n : ℕ} {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ}
    (hLout : ∀ v ∉ S, L v = coordForms K n v) (hcout : ∀ v ∉ S, c v = 0)
    {Q : ℝ} {x : Fin n → K} (hx : x ≠ 0) (hlt : twistedHeight L c Q x < 1) :
    S.Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hLeq : L = coordForms K n := funext fun v ↦ hLout v (by simp [hempty])
  have hceq : c = 0 := funext fun v ↦ hcout v (by simp [hempty])
  rw [hLeq, hceq, twistedHeight_coordForms_zero hx] at hlt
  have hge1 : 1 ≤ Height.mulHeight x ^ ((1 : ℝ) / Module.finrank ℚ K) :=
    Real.one_le_rpow (Height.one_le_mulHeight x) (by positivity)
  linarith

/-- Non-membership in a `K`-subspace is preserved upon lifting to a compositum `Ec`. -/
private theorem not_mem_span_compositum {K G F Ec : Type*} [Field K] [Field G] [Field F] [Field Ec]
    [Algebra K G] [Algebra K F] [Algebra K Ec] (ψG : G →ₐ[K] Ec) (ψF : F →ₐ[K] Ec)
    {N d : ℕ} (U : Submodule K (Fin N → K)) (w : Fin d → Fin N → G)
    (hU : liftSubmodule K G U = Submodule.span G (Set.range w))
    {y : Fin N → F} (hy : y ∉ liftSubmodule K F U) :
    (fun l ↦ ψF (y l)) ∉ Submodule.span Ec (Set.range fun i : Fin d ↦ fun l ↦ ψG (w i l)) := by
  intro hmem
  apply hy
  have hspan_le : Submodule.span Ec (Set.range fun i : Fin d ↦ fun l ↦ ψG (w i l)) ≤
      liftSubmodule K Ec U := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hwi : w i ∈ liftSubmodule K G U := by rw [hU]; exact Submodule.subset_span ⟨i, rfl⟩
    refine Submodule.span_induction
      (p := fun v _ ↦ (fun l ↦ ψG (v l)) ∈ liftSubmodule K Ec U)
      ?_ (by
        have h0 : (fun l : Fin N ↦ ψG ((0 : Fin N → G) l)) = 0 := by ext l; simp
        change (fun l : Fin N ↦ ψG ((0 : Fin N → G) l)) ∈ liftSubmodule K Ec U
        rw [h0]; exact Submodule.zero_mem _)
      (fun a b _ _ ha hb ↦ by
        have h : (fun l ↦ ψG ((a + b) l)) = (fun l ↦ ψG (a l)) + (fun l ↦ ψG (b l)) := by
          ext l; simp
        rw [h]; exact Submodule.add_mem _ ha hb)
      (fun r a _ ha ↦ by
        have h : (fun l ↦ ψG ((r • a) l)) = ψG r • (fun l ↦ ψG (a l)) := by ext l; simp
        rw [h]; exact Submodule.smul_mem _ _ ha) hwi
    rintro _ ⟨u, hu, rfl⟩
    have hu_eq : (fun l : Fin N ↦ ψG (liftVec K G u l)) = liftVec K Ec u := by
      ext l; simp [liftVec_apply]
    rw [hu_eq]
    exact mem_liftSubmodule_of_mem hu
  have hyEc : (fun l ↦ ψF (y l)) ∈ liftSubmodule K Ec U := hspan_le hmem
  let instAlgF : Algebra F Ec := ψF.toRingHom.toAlgebra
  have instTowerF : @IsScalarTower K F Ec _ _ _ :=
    @IsScalarTower.of_algebraMap_eq K F Ec _ _ _ _ instAlgF _ fun k ↦ (ψF.commutes k).symm
  have hlift_eq : @liftSubmodule F Ec _ _ instAlgF _ (liftSubmodule K F U) =
      liftSubmodule K Ec U :=
    @liftSubmodule_liftSubmodule K F Ec _ _ _ _ instAlgF _ instTowerF _ U
  rw [← hlift_eq] at hyEc
  exact @mem_of_liftVec_mem_liftSubmodule F Ec _ _ instAlgF _ _ y hyEc

/-- Step 5: Steinitz exchange + determinant exterior lower bound on ALL extensions `F / K`. -/
private theorem steinitz_exterior_lower_bound.{u}
    {K G : Type u} [Field K] [NumberField K] [Field G] [NumberField G] [Algebra K G]
    {n q : ℕ} (hq_pos : 1 ≤ q) {S : Finset (Place K)}
    {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ} {Q : ℝ}
    (hL : ∀ v, LinearIndependent K (L v)) (hLout : ∀ v ∉ S, L v = coordForms K n v)
    (hcout : ∀ v ∉ S, c v = 0) (hcsum : ∑ v ∈ S, ∑ i : Fin n, c v i = 0) (hQpos : 0 < Q)
    {w : Fin (extDim n q) → Fin (extDim n q) → G} {ν : Fin (extDim n q) → ℝ}
    (hw_li : LinearIndependent G w) (hν_pos : ∀ a, 0 < ν a) (hν_mono : Monotone ν)
    (hw_ht : ∀ a, twistedHeight (liftForms K G (wedgeQForms q L))
      (liftWeights K G (wedgeQWeights q c)) Q (w a) ≤
        ((q.factorial : ℝ) * (3 / 2 : ℝ) ^ q) * ν a)
    (hprod_ν_Mink : ∏ a : Fin (extDim n q), ν a ≤
      absMinkowskiConst n ^ (n - 1).choose (q - 1) *
        deltaL (fun v ↦ Matrix.of (L v)) ^ (n - 1).choose (q - 1)) :
    ∀ (b : Fin (extDim n q)) (F : Type u) [Field F] [NumberField F] [Algebra K F]
      (ψ : G →ₐ[K] F) (y : Fin (extDim n q) → F),
      y ∉ Submodule.span F (Set.range fun i : Fin b.1 ↦ fun l ↦ ψ (w ⟨i.1, by omega⟩ l)) →
      extSteinitzConst n q * ν b ≤
        twistedHeight (liftForms K F (wedgeQForms q L))
          (liftWeights K F (wedgeQWeights q c)) Q y := by
  classical
  let N := extDim n q
  intro b F _ _ _ ψ y hy_out
  have hwF_li : LinearIndependent F (fun j : Fin N ↦ fun l ↦ ψ (w j l)) :=
    linearIndependent_map_ringHom ψ.toRingHom hw_li
  let basF : Module.Basis (Fin N) F (Fin N → F) :=
    Module.Basis.mk hwF_li
      (hwF_li.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, Module.finrank_fin_fun])).ge
  have hbasF (j : Fin N) : basF j = fun l ↦ ψ (w j l) := by simp [basF]
  have hex_j₀ : ∃ j₀ : Fin N, b ≤ j₀ ∧ basF.repr y j₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hy_out
    rw [← basF.sum_repr y]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    by_cases hjb : j < b
    · rw [hbasF j]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j.1, hjb⟩, rfl⟩)
    · rw [hall j (not_lt.mp hjb), zero_smul]; exact Submodule.zero_mem _
  obtain ⟨j₀, hj₀b, hj₀_ne⟩ := hex_j₀
  let u : Fin N → Fin N → F := Function.update (fun j l ↦ ψ (w j l)) j₀ y
  have hu_ne (j : Fin N) (hj : j ≠ j₀) : u j = fun l ↦ ψ (w j l) :=
    Function.update_of_ne hj y (fun j l ↦ ψ (w j l))
  have hu_li : LinearIndependent F u := by
    refine Fintype.linearIndependent_iff.mpr fun g hg ↦ ?_
    have hg_j₀ : g j₀ = 0 := by
      have hrepr := congrArg (fun z ↦ basF.repr z j₀) hg
      rw [map_sum, map_zero, Finsupp.zero_apply, Finset.sum_apply'] at hrepr
      have hsum_single : ∑ j : Fin N, (basF.repr (g j • u j)) j₀ =
          g j₀ * basF.repr y j₀ := by
        rw [Finset.sum_eq_single j₀]
        · simp [u]
        · intro j _ hjj₀
          rw [map_smul, Finsupp.smul_apply, smul_eq_mul,
            show u j = basF j by rw [hu_ne j hjj₀, hbasF], basF.repr_self,
            Finsupp.single_eq_of_ne (Ne.symm hjj₀), mul_zero]
        · intro h; exact (h (Finset.mem_univ j₀)).elim
      rw [hsum_single] at hrepr
      exact (mul_eq_zero.mp hrepr).resolve_right hj₀_ne
    intro j
    by_cases hjj₀ : j = j₀
    · rwa [hjj₀]
    · have hg' : ∑ i : Fin N, g i • (fun l ↦ ψ (w i l)) = 0 := by
        rw [← hg]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hij : i = j₀
        · simp [hij, hg_j₀]
        · rw [hu_ne i hij]
      exact Fintype.linearIndependent_iff.mp hwF_li g hg' j
  have hu_span : Submodule.span F (Set.range u) = ⊤ :=
    hu_li.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, Module.finrank_fin_fun])
  have hdet_u := twistedSubspaceDet_le_mul_prod_twistedHeight (S := liftPlaces K S)
    (c := liftWeights K F (wedgeQWeights q c))
    (liftForms_linearIndependent (E := F) (wedgeQForms_linearIndependent hL))
    (fun _ hw ↦ liftForms_out (fun _ hv ↦ wedgeQForms_out hLout hv) hw)
    (fun _ hw ↦ liftWeights_out (fun _ hv ↦ wedgeQWeights_out hcout hv) hw) hQpos hu_li
  have hcsum_q : ∑ v ∈ S, ∑ a : Fin N, wedgeQWeights q c v a = 0 := by
    rw [sum_wedgeQWeights hq_pos S c, hcsum, mul_zero]
  rw [hu_span, ← liftSubmodule_top (K := K) (E := F),
    twistedSubspaceDet_lift (fun _ hv ↦ wedgeQForms_out hLout hv)
      (fun _ hv ↦ wedgeQWeights_out hcout hv) hQpos.le ⊤,
    twistedSubspaceDet_top_of_sum_zero (wedgeQForms_linearIndependent hL)
      (fun _ hv ↦ wedgeQForms_out hLout hv) (fun _ hv ↦ wedgeQWeights_out hcout hv)
      hcsum_q hQpos,
    deltaL_wedgeQ hq_pos hL hLout] at hdet_u
  have hprod_u_le : ∏ j : Fin N, twistedHeight (liftForms K F (wedgeQForms q L))
        (liftWeights K F (wedgeQWeights q c)) Q (u j) ≤
      twistedHeight (liftForms K F (wedgeQForms q L))
        (liftWeights K F (wedgeQWeights q c)) Q y *
      (((q.factorial : ℝ) * (3 / 2 : ℝ) ^ q) ^ (N - 1) *
        ∏ j ∈ Finset.univ.erase j₀, ν j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀), show u j₀ = y by simp [u]]
    refine mul_le_mul_of_nonneg_left ?_ (twistedHeight_nonneg hQpos.le _)
    calc ∏ j ∈ Finset.univ.erase j₀, twistedHeight (liftForms K F (wedgeQForms q L))
            (liftWeights K F (wedgeQWeights q c)) Q (u j)
        = ∏ j ∈ Finset.univ.erase j₀, twistedHeight (liftForms K G (wedgeQForms q L))
            (liftWeights K G (wedgeQWeights q c)) Q (w j) := by
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
          rw [hu_ne j hne]
          exact twistedHeight_algHom ψ (wedgeQForms_linearIndependent hL)
            (fun _ hv ↦ wedgeQForms_out hLout hv) (fun _ hv ↦ wedgeQWeights_out hcout hv)
            hQpos (w j)
      _ ≤ ∏ j ∈ Finset.univ.erase j₀, (((q.factorial : ℝ) * (3 / 2 : ℝ) ^ q) * ν j) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ twistedHeight_nonneg hQpos.le _) fun j _ ↦ hw_ht j
      _ = ((q.factorial : ℝ) * (3 / 2 : ℝ) ^ q) ^ (N - 1) *
            ∏ j ∈ Finset.univ.erase j₀, ν j := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem
            (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
  have hcomb : ν j₀ * (∏ j ∈ Finset.univ.erase j₀, ν j) ≤
      ((N.factorial : ℝ) * ((q.factorial : ℝ) * (3 / 2 : ℝ) ^ q) ^ (N - 1) *
        absMinkowskiConst n ^ (n - 1).choose (q - 1)) *
      twistedHeight (liftForms K F (wedgeQForms q L))
        (liftWeights K F (wedgeQWeights q c)) Q y *
      (∏ j ∈ Finset.univ.erase j₀, ν j) := by
    rw [Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
    calc ∏ a : Fin N, ν a
        ≤ absMinkowskiConst n ^ (n - 1).choose (q - 1) *
            deltaL (fun v ↦ Matrix.of (L v)) ^ (n - 1).choose (q - 1) := hprod_ν_Mink
      _ ≤ absMinkowskiConst n ^ (n - 1).choose (q - 1) *
            ((N.factorial : ℝ) * (twistedHeight (liftForms K F (wedgeQForms q L))
              (liftWeights K F (wedgeQWeights q c)) Q y *
              (((q.factorial : ℝ) * (3 / 2 : ℝ) ^ q) ^ (N - 1) *
                ∏ j ∈ Finset.univ.erase j₀, ν j))) :=
          mul_le_mul_of_nonneg_left
            (hdet_u.trans (mul_le_mul_of_nonneg_left hprod_u_le (Nat.cast_nonneg _)))
            (pow_nonneg (absMinkowskiConst_pos n).le _)
      _ = _ := by ring
  have hprod_er_pos : 0 < ∏ j ∈ Finset.univ.erase j₀, ν j :=
    Finset.prod_pos fun j _ ↦ hν_pos j
  have hcancel := le_of_mul_le_mul_right hcomb hprod_er_pos
  have hconst_pos : 0 < (N.factorial : ℝ) * ((q.factorial : ℝ) * (3 / 2 : ℝ) ^ q) ^ (N - 1) *
      absMinkowskiConst n ^ (n - 1).choose (q - 1) := by
    have := absMinkowskiConst_pos n
    have := Nat.factorial_pos N
    have := Nat.factorial_pos q
    positivity
  have hstep1 : extSteinitzConst n q * ν j₀ ≤
      twistedHeight (liftForms K F (wedgeQForms q L))
        (liftWeights K F (wedgeQWeights q c)) Q y := by
    dsimp only [extSteinitzConst]
    rw [inv_mul_le_iff₀ hconst_pos]
    exact hcancel
  exact (mul_le_mul_of_nonneg_left (hν_mono hj₀b) (extSteinitzConst_pos n q).le).trans hstep1

/-- Ratio bound `ν a / ν b ≤ Q ^ (q * (n * C_c + 1))` from `twistedHeight_ge_explicit` and
Minkowski product bound on `μ`. -/
private theorem ratio_bound_of_minima
    {K G : Type*} [Field K] [NumberField K] [Field G] [NumberField G] [Algebra K G]
    {n s q : ℕ} (hn1 : 1 ≤ n) {S : Finset (Place K)} (hS_card : S.card ≤ s)
    {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ} {C_c M Q : ℝ}
    (hM1 : 1 ≤ M) (hQ1 : 1 ≤ Q)
    (hL : ∀ v, LinearIndependent K (L v)) (hLout : ∀ v ∉ S, L v = coordForms K n v)
    (hLnorm : ∀ v ∈ S, ∀ i, ∃ j, L v i j = 1)
    (hLM : ∀ v ∈ S, ∀ i, twistedHeight (coordForms K n) 0 1 (L v i) ≤ M)
    (hcout : ∀ v ∉ S, c v = 0) (hcabs : ∑ v ∈ S, ∑ i : Fin n, |c v i| ≤ C_c)
    {v : Fin n → Fin n → G} {μ : Fin n → ℝ}
    (hv_li : LinearIndependent G v) (hμ_pos : ∀ j, 0 < μ j) (hμ_mono : Monotone μ)
    (hμ_hi : ∀ j, twistedHeight (liftForms K G L) (liftWeights K G c) Q (v j) ≤
      (3 / 2 : ℝ) * μ j)
    (hμ_prod : ∏ j : Fin n, μ j ≤ absMinkowskiConst n * ((n.factorial : ℝ) * M ^ n) ^ s)
    {σ : Equiv.Perm (Fin (extDim n q))}
    (hQ_rat : absMinkowskiConst n * (n.factorial : ℝ) ^ s *
        (2 * (n : ℝ) * ((n.factorial : ℝ) ^ 2) ^ s) ^ n *
        M ^ (n * s + 2 * n * s * n) ≤ Q)
    (a b : Fin (extDim n q)) :
    (∏ r : Fin q, μ (extIdx n q (σ a) r)) / (∏ r : Fin q, μ (extIdx n q (σ b) r)) ≤
      Q ^ ((q : ℝ) * ((n : ℝ) * C_c + 1)) := by
  have hQpos : 0 < Q := zero_lt_one.trans_le hQ1
  let C_low : ℝ := 2 * (n : ℝ) * ((n.factorial : ℝ) ^ 2) ^ s
  have hClow_pos : 0 < C_low := by
    dsimp [C_low]; have := Nat.factorial_pos n; positivity
  have hμ0_ge : (C_low * M ^ (2 * n * s) * Q ^ C_c)⁻¹ ≤ μ ⟨0, by omega⟩ := by
    have h1 := twistedHeight_ge_explicit (K := K) (F := G) hn1 hL hLout hLnorm hLM hM1 hcout
      hcabs hQ1 (hv_li.ne_zero ⟨0, by omega⟩)
    have h2 := hμ_hi ⟨0, by omega⟩
    have hbase1 : 1 ≤ (n.factorial : ℝ) ^ 2 * M ^ (2 * n) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_pow₀ (Nat.one_le_cast.mpr (Nat.factorial_pos n))) (one_le_pow₀ hM1)
    have hpow_le : ((n.factorial : ℝ) ^ 2 * M ^ (2 * n)) ^ S.card ≤
        ((n.factorial : ℝ) ^ 2 * M ^ (2 * n)) ^ s := pow_le_pow_right₀ hbase1 hS_card
    have hden_le : (n : ℝ) * ((n.factorial : ℝ) ^ 2 * M ^ (2 * n)) ^ S.card * Q ^ C_c ≤
        (n : ℝ) * ((n.factorial : ℝ) ^ 2 * M ^ (2 * n)) ^ s * Q ^ C_c := by gcongr
    have hden_pos1 : 0 < (n : ℝ) * ((n.factorial : ℝ) ^ 2 * M ^ (2 * n)) ^ S.card * Q ^ C_c := by
      have := Nat.factorial_pos n; positivity
    have h3 : ((n : ℝ) * ((n.factorial : ℝ) ^ 2 * M ^ (2 * n)) ^ s * Q ^ C_c)⁻¹ ≤
        2 * μ ⟨0, by omega⟩ := by
      calc ((n : ℝ) * ((n.factorial : ℝ) ^ 2 * M ^ (2 * n)) ^ s * Q ^ C_c)⁻¹
          ≤ ((n : ℝ) * ((n.factorial : ℝ) ^ 2 * M ^ (2 * n)) ^ S.card * Q ^ C_c)⁻¹ :=
            inv_anti₀ hden_pos1 hden_le
        _ ≤ twistedHeight (liftForms K G L) (liftWeights K G c) Q (v ⟨0, by omega⟩) := h1
        _ ≤ (3 / 2 : ℝ) * μ ⟨0, by omega⟩ := h2
        _ ≤ 2 * μ ⟨0, by omega⟩ := by linarith [hμ_pos ⟨0, by omega⟩]
    have hden_eq : C_low * M ^ (2 * n * s) * Q ^ C_c =
        2 * ((n : ℝ) * ((n.factorial : ℝ) ^ 2 * M ^ (2 * n)) ^ s * Q ^ C_c) := by
      dsimp [C_low]; rw [mul_pow, ← pow_mul]; ring
    rw [hden_eq, mul_inv, mul_comm (2 : ℝ)⁻¹]
    exact (mul_inv_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
  have hμ0_inv_le : (μ ⟨0, by omega⟩)⁻¹ ≤ C_low * M ^ (2 * n * s) * Q ^ C_c := by
    have hpos_d : 0 < C_low * M ^ (2 * n * s) * Q ^ C_c := by positivity
    have := inv_anti₀ (inv_pos.mpr hpos_d) hμ0_ge
    rwa [inv_inv] at this
  have hμ_last_mul : μ ⟨0, by omega⟩ ^ (n - 1) * μ ⟨n - 1, by omega⟩ ≤
      ∏ j : Fin n, μ j := by
    rw [← Finset.mul_prod_erase Finset.univ μ (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n)),
      mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hμ_pos _).le
    calc μ ⟨0, by omega⟩ ^ (n - 1)
        = ∏ _j ∈ Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n), μ ⟨0, by omega⟩ := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ j ∈ Finset.univ.erase (⟨n - 1, by omega⟩ : Fin n), μ j :=
          Finset.prod_le_prod₀ (fun _ _ ↦ (hμ_pos _).le) fun j _ ↦
            hμ_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))
  have hμ_ratio : μ ⟨n - 1, by omega⟩ / μ ⟨0, by omega⟩ ≤ Q ^ ((n : ℝ) * C_c + 1) := by
    have hμ0_pos := hμ_pos ⟨0, by omega⟩
    have h1 : μ ⟨n - 1, by omega⟩ / μ ⟨0, by omega⟩ =
        (μ ⟨0, by omega⟩ ^ (n - 1) * μ ⟨n - 1, by omega⟩) * (μ ⟨0, by omega⟩)⁻¹ ^ n := by
      rw [inv_pow, div_eq_mul_inv]
      have hpow : μ ⟨0, by omega⟩ ^ n = μ ⟨0, by omega⟩ ^ (n - 1) * μ ⟨0, by omega⟩ := by
        rw [← pow_succ, Nat.sub_add_cancel hn1]
      rw [hpow, mul_inv]
      field_simp [hμ0_pos.ne']
    rw [h1]
    have hprod_bound : ∏ j : Fin n, μ j ≤
        absMinkowskiConst n * (n.factorial : ℝ) ^ s * M ^ (n * s) := by
      calc ∏ j : Fin n, μ j
          ≤ absMinkowskiConst n * ((n.factorial : ℝ) * M ^ n) ^ s := hμ_prod
        _ = absMinkowskiConst n * (n.factorial : ℝ) ^ s * M ^ (n * s) := by
            rw [mul_pow, ← pow_mul]; ring
    have hinv_pow : (μ ⟨0, by omega⟩)⁻¹ ^ n ≤
        C_low ^ n * M ^ (2 * n * s * n) * Q ^ ((n : ℝ) * C_c) := by
      calc (μ ⟨0, by omega⟩)⁻¹ ^ n
          ≤ (C_low * M ^ (2 * n * s) * Q ^ C_c) ^ n :=
            pow_le_pow_left₀ (inv_nonneg.mpr hμ0_pos.le) hμ0_inv_le n
        _ = C_low ^ n * M ^ (2 * n * s * n) * Q ^ ((n : ℝ) * C_c) := by
            rw [mul_pow, mul_pow, ← pow_mul, ← Real.rpow_natCast (Q ^ C_c) n,
              ← Real.rpow_mul hQpos.le, mul_comm C_c (n : ℝ)]
    calc (μ ⟨0, by omega⟩ ^ (n - 1) * μ ⟨n - 1, by omega⟩) * (μ ⟨0, by omega⟩)⁻¹ ^ n
        ≤ (absMinkowskiConst n * (n.factorial : ℝ) ^ s * M ^ (n * s)) *
            (C_low ^ n * M ^ (2 * n * s * n) * Q ^ ((n : ℝ) * C_c)) :=
          mul_le_mul (hμ_last_mul.trans hprod_bound) hinv_pow (by positivity)
            (by have := absMinkowskiConst_pos n; positivity)
      _ = (absMinkowskiConst n * (n.factorial : ℝ) ^ s * C_low ^ n *
            M ^ (n * s + 2 * n * s * n)) * Q ^ ((n : ℝ) * C_c) := by
          rw [pow_add]; ring
      _ ≤ Q * Q ^ ((n : ℝ) * C_c) :=
          mul_le_mul_of_nonneg_right hQ_rat (Real.rpow_nonneg hQpos.le _)
      _ = Q ^ ((n : ℝ) * C_c + 1) := by
          rw [mul_comm, Real.rpow_add_one hQpos.ne']
  have hνa_le : ∏ r : Fin q, μ (extIdx n q (σ a) r) ≤ μ ⟨n - 1, by omega⟩ ^ q := by
    calc ∏ r : Fin q, μ (extIdx n q (σ a) r)
        ≤ ∏ _r : Fin q, μ ⟨n - 1, by omega⟩ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ (hμ_pos _).le) fun r _ ↦
            hμ_mono (Fin.mk_le_mk.mpr (by have := (extIdx n q (σ a) r).isLt; omega))
      _ = μ ⟨n - 1, by omega⟩ ^ q := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hνb_ge : μ ⟨0, by omega⟩ ^ q ≤ ∏ r : Fin q, μ (extIdx n q (σ b) r) := by
    calc μ ⟨0, by omega⟩ ^ q
        = ∏ _r : Fin q, μ ⟨0, by omega⟩ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ r : Fin q, μ (extIdx n q (σ b) r) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ (hμ_pos _).le) fun r _ ↦
            hμ_mono (Fin.mk_le_mk.mpr (Nat.zero_le _))
  calc (∏ r : Fin q, μ (extIdx n q (σ a) r)) / (∏ r : Fin q, μ (extIdx n q (σ b) r))
      ≤ μ ⟨n - 1, by omega⟩ ^ q / μ ⟨0, by omega⟩ ^ q :=
        div_le_div₀ (pow_nonneg (hμ_pos _).le q) hνa_le (pow_pos (hμ_pos _) q) hνb_ge
    _ = (μ ⟨n - 1, by omega⟩ / μ ⟨0, by omega⟩) ^ q := (div_pow _ _ q).symm
    _ ≤ (Q ^ ((n : ℝ) * C_c + 1)) ^ q :=
        pow_le_pow_left₀ (div_nonneg (hμ_pos _).le (hμ_pos _).le) hμ_ratio q
    _ = Q ^ ((q : ℝ) * ((n : ℝ) * C_c + 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hQpos.le, mul_comm]

/-- Step 6: Galois descent of gap-cut exterior subspaces, adapted basis `e`, hyperplane `H`,
determinant upper bound, and uniform cluster lower bound on all extensions `F / K`. -/
private theorem exists_cluster_flag_of_steinitz.{u}
    {K G : Type u} [Field K] [NumberField K] [Field G] [NumberField G] [Algebra K G]
    [IsGalois K G]
    {n p' q : ℕ} (hpq : p' + q = n) (hq_pos : 1 ≤ q)
    {S : Finset (Place K)} {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ} {Q : ℝ}
    (hL : ∀ v, LinearIndependent K (L v)) (hLout : ∀ v ∉ S, L v = coordForms K n v)
    (hcout : ∀ v ∉ S, c v = 0) (hQpos : 0 < Q)
    {v : Fin n → Fin n → G} (hv_li : LinearIndependent G v)
    {V : Submodule K (Fin n → K)}
    (hV_eq : liftSubmodule K G V =
      Submodule.span G (Set.range fun i : Fin p' ↦ v ⟨i.1, by omega⟩))
    {σ : Equiv.Perm (Fin (extDim n q))} {ν : Fin (extDim n q) → ℝ}
    (hN_ge2 : 2 ≤ extDim n q)
    (hν_pos : ∀ a, 0 < ν a) (hν_mono : Monotone ν)
    (hσ_last : σ ⟨extDim n q - 1, by omega⟩ = extEquiv n q (topBlock hpq))
    (hν_top_cut : extClusterRatio n q * ν ⟨extDim n q - 2, by omega⟩ <
      ν ⟨extDim n q - 1, by omega⟩)
    (hw_li : LinearIndependent G
      (fun a : Fin (extDim n q) ↦ extPlucker fun r : Fin q ↦ v (extIdx n q (σ a) r)))
    (hw_ht : ∀ a : Fin (extDim n q),
      twistedHeight (liftForms K G (wedgeQForms q L)) (liftWeights K G (wedgeQWeights q c)) Q
        (extPlucker fun r : Fin q ↦ v (extIdx n q (σ a) r)) ≤
        ((q.factorial : ℝ) * (3 / 2 : ℝ) ^ q) * ν a)
    (hsteinitz : ∀ (b : Fin (extDim n q)) (F : Type u) [Field F] [NumberField F] [Algebra K F]
      (ψ : G →ₐ[K] F) (y : Fin (extDim n q) → F),
      y ∉ Submodule.span F (Set.range fun i : Fin b.1 ↦ fun l ↦
        ψ (extPlucker (fun r : Fin q ↦ v (extIdx n q (σ ⟨i.1, by omega⟩) r)) l)) →
      extSteinitzConst n q * ν b ≤
        twistedHeight (liftForms K F (wedgeQForms q L))
          (liftWeights K F (wedgeQWeights q c)) Q y) :
    let N := extDim n q
    ∃ (H : Submodule K (Fin N → K)) (e : Fin N → Fin N → K),
      Module.finrank K H = N - 1 ∧
      (∀ u : Fin n → K, u ∈ V ↔
        ∀ (ω : Fin q → Fin n → K) (b : Fin q), ω b = u → extPlucker ω ∈ H) ∧
      LinearIndependent K e ∧
      Submodule.span K (Set.range fun i : Fin (N - 1) ↦ e ⟨i.1, by omega⟩) = H ∧
      twistedSubspaceDet (wedgeQForms q L) (wedgeQWeights q c) Q H ≤
        ((N - 1).factorial : ℝ) * ((q.factorial : ℝ) * (3 / 2 : ℝ) ^ q) ^ (N - 1) *
          ∏ a : Fin (N - 1), ν ⟨a.1, by omega⟩ ∧
      (∀ (F : Type u) [Field F] [NumberField F] [Algebra K F] (y : Fin N → F),
        y ≠ 0 → ∃ k : Fin N,
          y ∈ liftSubmodule K F
            (Submodule.span K (Set.range fun i : Fin (k.1 + 1) ↦ e ⟨i.1, by omega⟩)) ∧
          extClusterLowerConst n q * ν k ≤
            twistedHeight (liftForms K F (wedgeQForms q L))
              (liftWeights K F (wedgeQWeights q c)) Q y) := by
  classical
  intro N
  let w : Fin N → Fin N → G := fun a ↦ extPlucker fun r : Fin q ↦ v (extIdx n q (σ a) r)
  let a_top : Fin N := extEquiv n q (topBlock hpq)
  have hC_up_pos : (0 : ℝ) < (q.factorial : ℝ) * (3 / 2 : ℝ) ^ q := by
    have := Nat.factorial_pos q; positivity
  let spanW (d : ℕ) (hd : d ≤ N) : Submodule G (Fin N → G) :=
    Submodule.span G (Set.range fun i : Fin d ↦ w ⟨i.1, by omega⟩)
  let cuts : Finset ℕ := (Finset.range (N + 1)).filter fun d ↦
    d = 0 ∨ d = N ∨ ∃ (h0 : 0 < d) (hN : d < N),
      extClusterRatio n q * ν ⟨d - 1, by omega⟩ < ν ⟨d, hN⟩
  have hcuts_le : ∀ d ∈ cuts, d ≤ N := fun d hd ↦
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hd).1)
  have h0_mem_cuts : 0 ∈ cuts :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inl rfl⟩
  have hN_mem_cuts : N ∈ cuts :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Or.inr (Or.inl rfl)⟩
  have hNm1_mem_cuts : N - 1 ∈ cuts :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      Or.inr (Or.inr ⟨by omega, by omega, hν_top_cut⟩)⟩
  have hcut_gal (d : ℕ) (hd : d ∈ cuts) :
      ∃ U : Submodule K (Fin N → K), liftSubmodule K G U = spanW d (hcuts_le d hd) := by
    refine exists_liftSubmodule_of_galois_invariant (spanW d (hcuts_le d hd)) ?_
    rcases (Finset.mem_filter.mp hd).2 with rfl | rfl | ⟨h0, hdN, hgap_d⟩
    · intro σg z hz
      have hbot : spanW 0 (by omega) = ⊥ := by
        rw [Submodule.eq_bot_iff]; intro y hy
        refine Submodule.span_induction (p := fun y _ ↦ y = 0) ?_ rfl
          (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hy
        rintro _ ⟨i, _⟩; exact i.elim0
      rw [hbot, Submodule.mem_bot] at hz ⊢; ext i; simp [hz]
    · intro σg z _
      have htopW : spanW N le_rfl = ⊤ :=
        hw_li.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, Module.finrank_fin_fun])
      rw [htopW]; exact Submodule.mem_top
    · intro σg z hz
      refine Submodule.span_induction
        (p := fun y _ ↦ (fun l ↦ σg (y l)) ∈ spanW d (hcuts_le d hd))
        ?_ (by
          change (fun l : Fin N ↦ σg ((0 : Fin N → G) l)) ∈ spanW d (hcuts_le d hd)
          have h0z : (fun l : Fin N ↦ σg ((0 : Fin N → G) l)) = 0 := by ext l; simp
          rw [h0z]; exact Submodule.zero_mem _)
        (fun a b _ _ ha hb ↦ by
          have h : (fun l ↦ σg ((a + b) l)) = (fun l ↦ σg (a l)) + (fun l ↦ σg (b l)) := by
            ext l; simp
          rw [h]; exact Submodule.add_mem _ ha hb)
        (fun r a _ ha ↦ by
          have h : (fun l ↦ σg ((r • a) l)) = σg r • (fun l ↦ σg (a l)) := by
            ext l; simp
          rw [h]; exact Submodule.smul_mem _ _ ha) hz
      rintro _ ⟨i, rfl⟩
      by_contra hnot
      have h1 := hsteinitz ⟨d, hdN⟩ G (AlgHom.id K G) (fun l ↦ σg (w ⟨i.1, by omega⟩ l))
        (by simpa [spanW, w] using hnot)
      rw [twistedHeight_galois σg (wedgeQForms_linearIndependent hL)
        (fun _ hv ↦ wedgeQForms_out hLout hv)
        (fun _ hv ↦ wedgeQWeights_out hcout hv) hQpos] at h1
      have h2 := (hw_ht ⟨i.1, by omega⟩).trans
        (mul_le_mul_of_nonneg_left
          (hν_mono (b := ⟨d - 1, by omega⟩) (Fin.mk_le_mk.mpr (by have := i.isLt; omega)))
          hC_up_pos.le)
      have h3 : extSteinitzConst n q * ν ⟨d, hdN⟩ ≤
          ((q.factorial : ℝ) * (3 / 2 : ℝ) ^ q) * ν ⟨d - 1, by omega⟩ := h1.trans h2
      have h4 : ν ⟨d, hdN⟩ ≤
          (((q.factorial : ℝ) * (3 / 2 : ℝ) ^ q) / extSteinitzConst n q) *
            ν ⟨d - 1, by omega⟩ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (extSteinitzConst_pos n q)]
        linarith
      have h5 : extClusterRatio n q * ν ⟨d - 1, by omega⟩ <
          extClusterRatio n q * ν ⟨d - 1, by omega⟩ := by
        have : (((q.factorial : ℝ) * (3 / 2 : ℝ) ^ q) / extSteinitzConst n q) *
            ν ⟨d - 1, by omega⟩ < extClusterRatio n q * ν ⟨d - 1, by omega⟩ := by
          dsimp [extClusterRatio]; nlinarith [hν_pos ⟨d - 1, by omega⟩]
        exact (hgap_d.trans_le h4).trans this
      exact lt_irrefl _ h5
  let U : ∀ d, d ∈ cuts → Submodule K (Fin N → K) := fun d hd ↦ Classical.choose (hcut_gal d hd)
  have hU_lift (d : ℕ) (hd : d ∈ cuts) : liftSubmodule K G (U d hd) = spanW d (hcuts_le d hd) :=
    Classical.choose_spec (hcut_gal d hd)
  have hU_rank (d : ℕ) (hd : d ∈ cuts) : Module.finrank K (U d hd) = d := by
    rw [← finrank_liftSubmodule (K := K) (E := G), hU_lift d hd]
    dsimp only [spanW]
    have hdN : d ≤ N := hcuts_le d hd
    change Module.finrank G (Submodule.span G (Set.range
      (w ∘ fun i : Fin d ↦ (⟨i.1, by have := i.isLt; omega⟩ : Fin N)))) = d
    rw [finrank_span_eq_card (hw_li.comp (fun i : Fin d ↦ (⟨i.1, by have := i.isLt; omega⟩ : Fin N))
      (fun a b h ↦ Fin.ext (congrArg (Fin.val (n := N)) h))), Fintype.card_fin]
  have hU_mono (d₁ d₂ : ℕ) (h₁ : d₁ ∈ cuts) (h₂ : d₂ ∈ cuts) (hle : d₁ ≤ d₂) :
      U d₁ h₁ ≤ U d₂ h₂ := by
    intro z hz
    refine mem_of_liftVec_mem_liftSubmodule (K := K) (E := G) ?_
    rw [hU_lift d₂ h₂]
    refine Submodule.span_mono ?_ (hU_lift d₁ h₁ ▸ mem_liftSubmodule_of_mem hz)
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.1, by omega⟩, rfl⟩
  obtain ⟨e, he_li, he_cuts⟩ := exists_flag_adapted_basis cuts hcuts_le U hU_rank hU_mono
  let H : Submodule K (Fin N → K) := U (N - 1) hNm1_mem_cuts
  have hH_rank : Module.finrank K H = N - 1 := hU_rank (N - 1) hNm1_mem_cuts
  have hH_span_e : Submodule.span K (Set.range fun i : Fin (N - 1) ↦ e ⟨i.1, by omega⟩) = H :=
    he_cuts (N - 1) hNm1_mem_cuts
  have ha_top_idx (r : Fin q) : (extIdx n q a_top r).1 = p' + r.1 := by
    rw [extIdx_eq]; dsimp only [a_top]; rw [Equiv.symm_apply_apply]
    exact val_ofFinEmbEquiv_symm_topBlock hpq r
  have hH_char : ∀ u : Fin n → K, u ∈ V ↔
      ∀ (ω : Fin q → Fin n → K) (b : Fin q), ω b = u → extPlucker ω ∈ H := by
    refine wedgeHyperplane_determines_subspace hpq hv_li hV_eq ?_
    rw [hU_lift (N - 1) hNm1_mem_cuts]
    dsimp only [spanW]
    congr 1; ext z; constructor
    · rintro ⟨i, rfl⟩
      have hne_top : σ ⟨i.1, by omega⟩ ≠ a_top := fun h ↦ by
        have := σ.injective (h.trans hσ_last.symm)
        have hv := congrArg (Fin.val (n := N)) this; dsimp at hv; have := i.isLt; omega
      have hne_tb : (extEquiv n q).symm (σ ⟨i.1, by omega⟩) ≠ topBlock hpq := fun h ↦
        hne_top ((extEquiv n q).symm.injective (by simpa [a_top] using h))
      obtain ⟨j, hj_mem, hj_lt⟩ := exists_lt_of_ne_topBlock hpq hne_tb
      obtain ⟨r, hr⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem _ j).mpr hj_mem
      exact ⟨σ ⟨i.1, by omega⟩, ⟨r, by simpa [extIdx_eq, hr] using hj_lt⟩, rfl⟩
    · rintro ⟨a, ⟨r, hr⟩, rfl⟩
      have ha_ne : a ≠ a_top := fun h ↦ by
        have := ha_top_idx r; rw [← h] at this; omega
      have hidx_lt : (σ.symm a).1 < N - 1 := by
        have hne : σ.symm a ≠ ⟨N - 1, by omega⟩ := fun h ↦ by
          have h1 : a = a_top := by
            have h2 := (congrArg σ h).trans hσ_last
            simpa only [Equiv.apply_symm_apply] using h2
          exact ha_ne h1
        have hlt := (σ.symm a).isLt
        have hval_ne : (σ.symm a).1 ≠ N - 1 := fun h ↦ hne (Fin.ext h)
        omega
      exact ⟨⟨(σ.symm a).1, hidx_lt⟩, by simp [w]⟩
  have hH_det_le : twistedSubspaceDet (wedgeQForms q L) (wedgeQWeights q c) Q H ≤
      ((N - 1).factorial : ℝ) * ((q.factorial : ℝ) * (3 / 2 : ℝ) ^ q) ^ (N - 1) *
        ∏ a : Fin (N - 1), ν ⟨a.1, by omega⟩ := by
    rw [← twistedSubspaceDet_lift (K := K) (E := G)
      (fun _ hv ↦ wedgeQForms_out hLout hv) (fun _ hv ↦ wedgeQWeights_out hcout hv) hQpos.le H,
      hU_lift (N - 1) hNm1_mem_cuts]
    have hw_sub_li : LinearIndependent G (fun i : Fin (N - 1) ↦ w ⟨i.1, by omega⟩) :=
      hw_li.comp (fun i : Fin (N - 1) ↦ (⟨i.1, by omega⟩ : Fin N))
        (fun a b h ↦ Fin.ext (congrArg (Fin.val (n := N)) h))
    have h1 := twistedSubspaceDet_le_mul_prod_twistedHeight (S := liftPlaces K S)
      (c := liftWeights K G (wedgeQWeights q c))
      (liftForms_linearIndependent (E := G) (wedgeQForms_linearIndependent hL))
      (fun _ hw ↦ liftForms_out (fun _ hv ↦ wedgeQForms_out hLout hv) hw)
      (fun _ hw ↦ liftWeights_out (fun _ hv ↦ wedgeQWeights_out hcout hv) hw) hQpos hw_sub_li
    refine h1.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc ∏ i : Fin (N - 1), twistedHeight (liftForms K G (wedgeQForms q L))
            (liftWeights K G (wedgeQWeights q c)) Q (w ⟨i.1, by omega⟩)
        ≤ ∏ i : Fin (N - 1), (((q.factorial : ℝ) * (3 / 2 : ℝ) ^ q) * ν ⟨i.1, by omega⟩) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ twistedHeight_nonneg hQpos.le _) fun i _ ↦ hw_ht _
      _ = ((q.factorial : ℝ) * (3 / 2 : ℝ) ^ q) ^ (N - 1) *
            ∏ i : Fin (N - 1), ν ⟨i.1, by omega⟩ := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcluster_lo : ∀ (F : Type u) [Field F] [NumberField F] [Algebra K F] (y : Fin N → F),
      y ≠ 0 → ∃ k : Fin N,
        y ∈ liftSubmodule K F
          (Submodule.span K (Set.range fun i : Fin (k.1 + 1) ↦ e ⟨i.1, by omega⟩)) ∧
        extClusterLowerConst n q * ν k ≤
          twistedHeight (liftForms K F (wedgeQForms q L))
            (liftWeights K F (wedgeQWeights q c)) Q y := by
    intro F _ _ _ y hy0
    let S_y : Finset ℕ := cuts.filter fun d ↦
      ∃ hd : d ∈ cuts, y ∈ liftSubmodule K F (U d hd)
    have hSy_ne : S_y.Nonempty := by
      refine ⟨N, Finset.mem_filter.mpr ⟨hN_mem_cuts, hN_mem_cuts, ?_⟩⟩
      have hUN_top : U N hN_mem_cuts = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [hU_rank N hN_mem_cuts, Module.finrank_fin_fun]
      rw [hUN_top, liftSubmodule_top]; exact Submodule.mem_top
    set d := S_y.min' hSy_ne
    have hd_filt := Finset.mem_filter.mp (S_y.min'_mem hSy_ne)
    have hd_cuts : d ∈ cuts := hd_filt.1
    have hy_Ud : y ∈ liftSubmodule K F (U d hd_cuts) := hd_filt.2.choose_spec
    have hd_pos : 0 < d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have hU0 : U d hd_cuts = ⊥ := Submodule.finrank_eq_zero.mp (by rw [hU_rank d hd_cuts, hd0])
      rw [hU0, liftSubmodule_bot, Submodule.mem_bot] at hy_Ud
      exact hy0 hy_Ud
    have hd_leN : d ≤ N := hcuts_le d hd_cuts
    let cuts_lt : Finset ℕ := cuts.filter fun d' ↦ d' < d
    have hclt_ne : cuts_lt.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0_mem_cuts, hd_pos⟩⟩
    set d_prev := cuts_lt.max' hclt_ne
    have hdprev_filt := Finset.mem_filter.mp (cuts_lt.max'_mem hclt_ne)
    have hdprev_cuts : d_prev ∈ cuts := hdprev_filt.1
    have hdprev_lt : d_prev < d := hdprev_filt.2
    have hy_not_prev : y ∉ liftSubmodule K F (U d_prev hdprev_cuts) := by
      intro hmem
      have hmemS : d_prev ∈ S_y := Finset.mem_filter.mpr ⟨hdprev_cuts, hdprev_cuts, hmem⟩
      have hle := S_y.min'_le d_prev hmemS
      omega
    have hspread : ν ⟨d - 1, by omega⟩ ≤ extClusterRatio n q ^ N * ν ⟨d_prev, by omega⟩ := by
      have hstep (t : ℕ) (ht : d_prev + t < d) :
          ν ⟨d_prev + t, by omega⟩ ≤ extClusterRatio n q ^ t * ν ⟨d_prev, by omega⟩ := by
        induction t with
        | zero => simp
        | succ t ih =>
          have hnot_cut : d_prev + t + 1 ∉ cuts := by
            intro hmem
            have hmem' : d_prev + t + 1 ∈ cuts_lt := Finset.mem_filter.mpr ⟨hmem, by omega⟩
            have hle := cuts_lt.le_max' (d_prev + t + 1) hmem'
            omega
          have hratio : ν ⟨d_prev + t + 1, by omega⟩ ≤
              extClusterRatio n q * ν ⟨d_prev + t, by omega⟩ := by
            by_contra hgt; push Not at hgt
            apply hnot_cut
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
              Or.inr (Or.inr ⟨by omega, by omega, by simpa using hgt⟩)⟩
          calc ν ⟨d_prev + (t + 1), by omega⟩
              ≤ extClusterRatio n q * ν ⟨d_prev + t, by omega⟩ := hratio
            _ ≤ extClusterRatio n q * (extClusterRatio n q ^ t * ν ⟨d_prev, by omega⟩) :=
                mul_le_mul_of_nonneg_left (ih (by omega))
                  (zero_lt_one.trans (one_lt_extClusterRatio n q)).le
            _ = extClusterRatio n q ^ (t + 1) * ν ⟨d_prev, by omega⟩ := by
                rw [pow_succ', mul_assoc]
      have h1 := hstep (d - 1 - d_prev) (by omega)
      have heq : (⟨d_prev + (d - 1 - d_prev), by omega⟩ : Fin N) = ⟨d - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (one_lt_extClusterRatio n q).le (by omega)) (hν_pos _).le)
    obtain ⟨Ec, _, hNF_Ec, _, _, ⟨ψG⟩, ⟨ψF⟩⟩ :=
      exists_compositum₂ (K := K) (E₁ := G) (E₂ := F)
    have hyEc_out : (fun l ↦ ψF (y l)) ∉
        Submodule.span Ec (Set.range fun i : Fin d_prev ↦ fun l ↦ ψG (w ⟨i.1, by omega⟩ l)) :=
      not_mem_span_compositum ψG ψF (U d_prev hdprev_cuts)
        (fun i : Fin d_prev ↦ w ⟨i.1, by omega⟩) (hU_lift d_prev hdprev_cuts) hy_not_prev
    have hst := hsteinitz ⟨d_prev, by omega⟩ Ec ψG (fun l ↦ ψF (y l)) hyEc_out
    rw [twistedHeight_algHom ψF (wedgeQForms_linearIndependent hL)
      (fun _ hv ↦ wedgeQForms_out hLout hv)
      (fun _ hv ↦ wedgeQWeights_out hcout hv) hQpos] at hst
    refine ⟨⟨d - 1, by omega⟩, ?_, ?_⟩
    · have hspan_d : Submodule.span K (Set.range fun i : Fin ((d - 1) + 1) ↦ e ⟨i.1, by omega⟩) =
          U d hd_cuts := by
        rw [← he_cuts d hd_cuts]
        congr 1; ext z; simp only [Set.mem_range]
        constructor
        · rintro ⟨i, rfl⟩; exact ⟨⟨i.1, by have := i.isLt; omega⟩, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨⟨i.1, by have := i.isLt; omega⟩, rfl⟩
      rwa [hspan_d]
    · have hRpow_pos : 0 < extClusterRatio n q ^ N :=
        pow_pos (zero_lt_one.trans (one_lt_extClusterRatio n q)) N
      calc extClusterLowerConst n q * ν ⟨d - 1, by omega⟩
          = extSteinitzConst n q * (ν ⟨d - 1, by omega⟩ / extClusterRatio n q ^ N) := by
            dsimp [extClusterLowerConst]; ring
        _ ≤ extSteinitzConst n q * ν ⟨d_prev, by omega⟩ := by
            refine mul_le_mul_of_nonneg_left ?_ (extSteinitzConst_pos n q).le
            rwa [div_le_iff₀ hRpow_pos, mul_comm]
        _ ≤ twistedHeight (liftForms K F (wedgeQForms q L))
              (liftWeights K F (wedgeQWeights q c)) Q y := hst
  exact ⟨H, e, hH_rank, hH_char, he_li, hH_span_e, hH_det_le, hcluster_lo⟩

/-- Steps 1–3: find a gap index `p` in the greedy exact-infimum successive minima over a Galois
extension `G / K` and descend `span_G(v 0, ..., v p)` to a `K`-subspace `V` containing `x`. -/
private theorem exists_gap_subspace_minima.{u}
    {n s : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ)
    {K : Type u} [Field K] [NumberField K]
    {S : Finset (Place K)} (hS_card : S.card ≤ s)
    {L : Place K → Fin n → Fin n → K} {c : Place K → Fin n → ℝ}
    {M Q : ℝ} (hM1 : 1 ≤ M) (hQ2 : 2 ≤ Q)
    (hL : ∀ v, LinearIndependent K (L v))
    (hLout : ∀ v ∉ S, L v = coordForms K n v)
    (hLnorm : ∀ v ∈ S, ∀ i, ∃ j, L v i j = 1)
    (hLM : ∀ v ∈ S, ∀ i, twistedHeight (coordForms K n) 0 1 (L v i) ≤ M)
    (hcout : ∀ v ∉ S, c v = 0)
    (hcsum : ∑ v ∈ S, ∑ i : Fin n, c v i = 0)
    {Rmax : ℝ} (hRmax_ge2 : 2 ≤ Rmax) (hQgap_gt_Rmax : Rmax < Q ^ (δ / n))
    (hCdet_le : (n.factorial : ℝ) * (3 / 2 : ℝ) ^ n * (n.factorial : ℝ) ^ s * M ^ (n * s) ≤
      Q ^ (δ / 2))
    {x : Fin n → K} (hx0 : x ≠ 0) (hx_small : twistedHeight L c Q x ≤ Q ^ (-δ)) :
    ∃ (G : Type u) (_ : Field G) (_ : NumberField G) (_ : Algebra K G) (_ : IsGalois K G)
      (v : Fin n → Fin n → G) (μ : Fin n → ℝ) (p : Fin (n - 1))
      (V : Submodule K (Fin n → K)),
      LinearIndependent G v ∧
      (∀ j, 0 < μ j) ∧
      Monotone μ ∧
      (∀ j, twistedHeight (liftForms K G L) (liftWeights K G c) Q (v j) ≤ (3 / 2 : ℝ) * μ j) ∧
      ∏ j : Fin n, μ j ≤ absMinkowskiConst n * deltaL (fun v ↦ Matrix.of (L v)) ∧
      deltaL (fun v ↦ Matrix.of (L v)) ≤ ((n.factorial : ℝ) * M ^ n) ^ s ∧
      Q ^ (δ / n) * μ ⟨p.1, by omega⟩ ≤ μ ⟨p.1 + 1, by omega⟩ ∧
      liftSubmodule K G V =
        Submodule.span G (Set.range fun i : Fin (p.1 + 1) ↦ v ⟨i.1, by omega⟩) ∧
      Module.finrank K V = p.1 + 1 ∧
      x ∈ V := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hQ1 : 1 ≤ Q := by linarith
  have hQpos : 0 < Q := by linarith
  have hMpos : 0 < M := by linarith
  obtain ⟨G, _, hNF_G, _, hGal_G, v, μ, hv_li, hμ_pos, hμ_mono, _, hμ_hi, hμ_inf, hμ_prod⟩ :=
    exists_greedy_minima_basis (K := K) hn1 hL hLout hcout hQpos
  have htop_det : twistedSubspaceDet L c Q ⊤ = deltaL (fun v ↦ Matrix.of (L v)) :=
    twistedSubspaceDet_top_of_sum_zero hL hLout hcout hcsum hQpos
  rw [htop_det] at hμ_prod
  have hdelta_bds := deltaL_bounds hn1 hL hLout hLnorm hLM hM1
  have hB1 : 1 ≤ (n.factorial : ℝ) * M ^ n :=
    one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr (Nat.factorial_pos n)) (one_le_pow₀ hM1)
  have hdelta_lo_s : ((n.factorial : ℝ) * M ^ n) ^ (-(s : ℝ)) ≤
      deltaL (fun v ↦ Matrix.of (L v)) := by
    refine le_trans ?_ hdelta_bds.1
    exact Real.rpow_le_rpow_of_exponent_le hB1
      (by exact_mod_cast (Int.neg_le_neg (Int.ofNat_le.mpr hS_card)))
  have hdelta_hi_s : deltaL (fun v ↦ Matrix.of (L v)) ≤ ((n.factorial : ℝ) * M ^ n) ^ s :=
    hdelta_bds.2.trans (pow_le_pow_right₀ hB1 hS_card)
  have hprod_μ_lo : Q ^ (-(δ / 2)) ≤ ∏ j : Fin n, μ j := by
    have hv_span_top : Submodule.span G (Set.range v) = ⊤ :=
      hv_li.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, Module.finrank_fin_fun])
    have hdet_le := twistedSubspaceDet_le_mul_prod_twistedHeight
      (S := liftPlaces K S) (c := liftWeights K G c)
      (liftForms_linearIndependent (E := G) hL)
      (fun _ hw ↦ liftForms_out hLout hw) (fun _ hw ↦ liftWeights_out hcout hw) hQpos hv_li
    rw [hv_span_top, ← liftSubmodule_top (K := K) (E := G),
      twistedSubspaceDet_lift hLout hcout hQpos.le ⊤, htop_det] at hdet_le
    have hprod_hi : ∏ j : Fin n, twistedHeight (liftForms K G L) (liftWeights K G c) Q (v j) ≤
        (3 / 2 : ℝ) ^ n * ∏ j : Fin n, μ j := by
      calc ∏ j : Fin n, twistedHeight (liftForms K G L) (liftWeights K G c) Q (v j)
          ≤ ∏ j : Fin n, ((3 / 2 : ℝ) * μ j) :=
            Finset.prod_le_prod₀ (fun j _ ↦ twistedHeight_nonneg hQpos.le _) fun j _ ↦ hμ_hi j
        _ = (3 / 2 : ℝ) ^ n * ∏ j : Fin n, μ j := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 : deltaL (fun v ↦ Matrix.of (L v)) ≤
        (n.factorial : ℝ) * (3 / 2 : ℝ) ^ n * ∏ j : Fin n, μ j := by
      calc deltaL (fun v ↦ Matrix.of (L v))
          ≤ (n.factorial : ℝ) *
              ∏ j, twistedHeight (liftForms K G L) (liftWeights K G c) Q (v j) := hdet_le
        _ ≤ (n.factorial : ℝ) * ((3 / 2 : ℝ) ^ n * ∏ j, μ j) := by gcongr
        _ = (n.factorial : ℝ) * (3 / 2 : ℝ) ^ n * ∏ j, μ j := by ring
    let C_det : ℝ := (n.factorial : ℝ) * (3 / 2 : ℝ) ^ n * (n.factorial : ℝ) ^ s
    have hinv_le : Q ^ (-(δ / 2)) ≤ (C_det * M ^ (n * s))⁻¹ := by
      rw [Real.rpow_neg hQpos.le]
      exact inv_anti₀ (by dsimp [C_det]; have := Nat.factorial_pos n; positivity) hCdet_le
    refine hinv_le.trans ?_
    have hdenom_eq : C_det * M ^ (n * s) =
        ((n.factorial : ℝ) * (3 / 2 : ℝ) ^ n) * ((n.factorial : ℝ) * M ^ n) ^ s := by
      dsimp [C_det]; rw [mul_pow, ← pow_mul]; ring
    rw [hdenom_eq, inv_le_iff_one_le_mul₀ (by have := Nat.factorial_pos n; positivity)]
    have h2 : (1 : ℝ) ≤ ((n.factorial : ℝ) * M ^ n) ^ s * deltaL (fun v ↦ Matrix.of (L v)) := by
      have hpos_B : 0 < ((n.factorial : ℝ) * M ^ n) ^ s := by
        have := Nat.factorial_pos n; positivity
      have hLHS : ((n.factorial : ℝ) * M ^ n) ^ s * ((n.factorial : ℝ) * M ^ n) ^ (-(s : ℝ)) =
          1 := by
        rw [← Real.rpow_natCast _ s,
          ← Real.rpow_add (by have := Nat.factorial_pos n; positivity),
          add_neg_cancel, Real.rpow_zero]
      exact hLHS ▸ mul_le_mul_of_nonneg_left hdelta_lo_s hpos_B.le
    calc (1 : ℝ)
        ≤ ((n.factorial : ℝ) * M ^ n) ^ s * deltaL (fun v ↦ Matrix.of (L v)) := h2
      _ ≤ ((n.factorial : ℝ) * M ^ n) ^ s *
            ((n.factorial : ℝ) * (3 / 2 : ℝ) ^ n * ∏ j, μ j) := by gcongr
      _ = (∏ j, μ j) *
            ((n.factorial : ℝ) * (3 / 2 : ℝ) ^ n * ((n.factorial : ℝ) * M ^ n) ^ s) := by ring
  let spanV (k : ℕ) (hk : k ≤ n) : Submodule G (Fin n → G) :=
    Submodule.span G (Set.range fun i : Fin k ↦ v ⟨i.1, by omega⟩)
  have hxG_ht : twistedHeight (liftForms K G L) (liftWeights K G c) Q (liftVec K G x) ≤
      Q ^ (-δ) := by
    rw [twistedHeight_lift hL hLout hcout hQpos x]; exact hx_small
  have hmem_n : liftVec K G x ∈ spanV n le_rfl := by
    have htopV : spanV n le_rfl = ⊤ :=
      hv_li.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, Module.finrank_fin_fun])
    rw [htopV]; exact Submodule.mem_top
  let S_x : Finset (Fin (n + 1)) :=
    Finset.univ.filter fun k : Fin (n + 1) ↦ liftVec K G x ∈ spanV k.1 (Nat.le_of_lt_succ k.2)
  have hSx_ne : S_x.Nonempty := ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem_n⟩⟩
  set jx_fin : Fin (n + 1) := S_x.min' hSx_ne
  set jx : ℕ := jx_fin.1
  have hjx_le : jx ≤ n := Nat.le_of_lt_succ jx_fin.2
  have hjx_mem : liftVec K G x ∈ spanV jx hjx_le := (Finset.mem_filter.mp (S_x.min'_mem hSx_ne)).2
  have hjx_pos : 1 ≤ jx := by
    by_contra h0
    have hjx0 : jx = 0 := by omega
    have hbot : spanV jx hjx_le = ⊥ := by
      rw [Submodule.eq_bot_iff]; intro z hz
      refine Submodule.span_induction (p := fun y _ ↦ y = 0) ?_ rfl
        (fun _ _ _ _ ha hb ↦ by simp [ha, hb]) (fun _ _ _ ha ↦ by simp [ha]) hz
      rintro _ ⟨i, _⟩; exact (by have := i.isLt; omega : False).elim
    rw [hbot, Submodule.mem_bot] at hjx_mem
    exact hx0 ((liftVec_eq_zero_iff x).mp hjx_mem)
  have hjx_not_prev : liftVec K G x ∉ spanV (jx - 1) (by omega) := by
    intro hmem
    have hmemS : (⟨jx - 1, by omega⟩ : Fin (n + 1)) ∈ S_x :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
    have hle := S_x.min'_le ⟨jx - 1, by omega⟩ hmemS
    have : jx ≤ jx - 1 := Fin.le_iff_val_le_val.mp hle
    omega
  have hμ_jx_le : μ ⟨jx - 1, by omega⟩ ≤ Q ^ (-δ) := by
    have h1 := hμ_inf ⟨jx - 1, by omega⟩ G (AlgHom.id K G) (liftVec K G x)
      (by simpa [spanV] using hjx_not_prev)
    exact h1.trans hxG_ht
  have hjx_lt_n : jx < n := by
    by_contra hge
    have hjxn : jx = n := by omega
    have hall : ∀ j : Fin n, μ j ≤ Q ^ (-δ) := fun j ↦
      (hμ_mono (show j ≤ ⟨jx - 1, by omega⟩ from
        Fin.mk_le_mk.mpr (by have := j.isLt; omega))).trans hμ_jx_le
    have hprod_hi : ∏ j : Fin n, μ j ≤ Q ^ (-(n : ℝ) * δ) := by
      calc ∏ j : Fin n, μ j
          ≤ ∏ _j : Fin n, Q ^ (-δ) :=
            Finset.prod_le_prod₀ (fun j _ ↦ (hμ_pos j).le) fun j _ ↦ hall j
        _ = (Q ^ (-δ)) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ = Q ^ (-(n : ℝ) * δ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hQpos.le]; congr 1; ring
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hlt : Q ^ (-(n : ℝ) * δ) < Q ^ (-(δ / 2)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by nlinarith)
    linarith
  have hex_gap : ∃ r : Fin (n - 1), jx - 1 ≤ r.1 ∧
      Q ^ (δ / n) * μ ⟨r.1, by omega⟩ ≤ μ ⟨r.1 + 1, by omega⟩ := by
    by_contra hnogap; push Not at hnogap
    have hstep (k : ℕ) (hk : jx - 1 + k < n) :
        μ ⟨jx - 1 + k, hk⟩ ≤ Q ^ ((k : ℝ) * (δ / n)) * μ ⟨jx - 1, by omega⟩ := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hlt := hnogap ⟨jx - 1 + k, by omega⟩ (by dsimp; omega)
        have h1 := ih (by omega)
        have h2 : μ ⟨jx - 1 + (k + 1), hk⟩ < Q ^ (δ / n) * μ ⟨jx - 1 + k, by omega⟩ := by
          convert hlt using 2
        calc μ ⟨jx - 1 + (k + 1), hk⟩
            ≤ Q ^ (δ / n) * μ ⟨jx - 1 + k, by omega⟩ := h2.le
          _ ≤ Q ^ (δ / n) * (Q ^ ((k : ℝ) * (δ / n)) * μ ⟨jx - 1, by omega⟩) :=
              mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hQpos.le _)
          _ = Q ^ (((k + 1 : ℕ) : ℝ) * (δ / n)) * μ ⟨jx - 1, by omega⟩ := by
              rw [← mul_assoc, ← Real.rpow_add hQpos]; congr 2; push_cast; ring
    have hlast : μ ⟨n - 1, by omega⟩ ≤ Q ^ (((n - jx : ℕ) : ℝ) * (δ / n)) * Q ^ (-δ) := by
      have hs := hstep (n - jx) (by omega)
      have heq : (⟨jx - 1 + (n - jx), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq] at hs
      exact hs.trans (mul_le_mul_of_nonneg_left hμ_jx_le (Real.rpow_nonneg hQpos.le _))
    have hlast_le : μ ⟨n - 1, by omega⟩ ≤ Q ^ (-(jx : ℝ) * (δ / n)) := by
      refine hlast.trans_eq ?_
      rw [← Real.rpow_add hQpos]; congr 1
      have hcast : ((n - jx : ℕ) : ℝ) = (n : ℝ) - (jx : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [hcast]; field_simp; ring
    have hprod_hi : ∏ j : Fin n, μ j ≤ Q ^ (-δ) := by
      have h1 : ∏ j : Fin n, μ j ≤
          (∏ _j ∈ Finset.univ.filter (fun j : Fin n ↦ j.1 < jx), Q ^ (-δ)) *
          (∏ _j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < jx),
            Q ^ (-(jx : ℝ) * (δ / n))) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n ↦ j.1 < jx)]
        refine mul_le_mul ?_ ?_
          (Finset.prod_nonneg fun j _ ↦ (hμ_pos j).le)
          (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg hQpos.le _)
        · refine Finset.prod_le_prod₀ (fun j _ ↦ (hμ_pos j).le) fun j hj ↦ ?_
          have hjlt := (Finset.mem_filter.mp hj).2
          exact (hμ_mono (Fin.mk_le_mk.mpr (by omega))).trans hμ_jx_le
        · refine Finset.prod_le_prod₀ (fun j _ ↦ (hμ_pos j).le) fun j _ ↦ ?_
          exact (hμ_mono (Fin.mk_le_mk.mpr (by have := j.isLt; omega))).trans hlast_le
      have hc1 : (Finset.univ.filter (fun j : Fin n ↦ j.1 < jx)).card = jx := by
        let emb : Fin jx ↪ Fin n :=
          ⟨fun i ↦ ⟨i.1, by omega⟩, fun a b h ↦ Fin.ext (congrArg (Fin.val (n := n)) h)⟩
        have hbij : (Finset.univ.filter (fun j : Fin n ↦ j.1 < jx)) =
            (Finset.univ : Finset (Fin jx)).map emb := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          constructor
          · intro hj; exact ⟨⟨j.1, hj⟩, Fin.ext rfl⟩
          · rintro ⟨i, hi⟩; rw [← hi]; exact i.2
        rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      have hc2 : (Finset.univ.filter (fun j : Fin n ↦ ¬ j.1 < jx)).card = n - jx := by
        have hadd := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n))) (p := fun j : Fin n ↦ j.1 < jx)
        rw [hc1, Finset.card_univ, Fintype.card_fin] at hadd; omega
      rw [Finset.prod_const, Finset.prod_const, hc1, hc2, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul hQpos.le, ← Real.rpow_mul hQpos.le, ← Real.rpow_add hQpos] at h1
      refine h1.trans (Real.rpow_le_rpow_of_exponent_le hQ1 ?_)
      have hjx1 : (1 : ℝ) ≤ jx := Nat.one_le_cast.mpr hjx_pos
      have hsub : 0 ≤ ((n - jx : ℕ) : ℝ) * ((jx : ℝ) * (δ / n)) := by positivity
      have heq : -(δ : ℝ) * (jx : ℝ) + -(jx : ℝ) * (δ / n) * ((n - jx : ℕ) : ℝ) ≤ -δ := by
        nlinarith
      linarith
    have hlt : Q ^ (-δ) < Q ^ (-(δ / 2)) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
    linarith
  obtain ⟨p, hp_ge, hgap_μ⟩ := hex_gap
  set p' : ℕ := p.1 + 1
  have hp'_lt : p' < n := by omega
  have hV_gal : ∀ (σg : G ≃ₐ[K] G) (z : Fin n → G),
      z ∈ spanV p' (by omega) → (fun l ↦ σg (z l)) ∈ spanV p' (by omega) := by
    intro σg z hz
    refine Submodule.span_induction (p := fun y _ ↦ (fun l ↦ σg (y l)) ∈ spanV p' (by omega))
      ?_ (by
        change (fun l : Fin n ↦ σg ((0 : Fin n → G) l)) ∈ spanV p' (by omega)
        have h0 : (fun l : Fin n ↦ σg ((0 : Fin n → G) l)) = 0 := by ext l; simp
        rw [h0]; exact Submodule.zero_mem _)
      (fun a b _ _ ha hb ↦ by
        have h : (fun l ↦ σg ((a + b) l)) = (fun l ↦ σg (a l)) + (fun l ↦ σg (b l)) := by
          ext l; simp
        rw [h]; exact Submodule.add_mem _ ha hb)
      (fun r a _ ha ↦ by
        have h : (fun l ↦ σg ((r • a) l)) = σg r • (fun l ↦ σg (a l)) := by
          ext l; simp
        rw [h]; exact Submodule.smul_mem _ _ ha) hz
    rintro _ ⟨i, rfl⟩
    by_contra hnot
    have h1 := hμ_inf ⟨p', hp'_lt⟩ G (AlgHom.id K G) (fun l ↦ σg (v ⟨i.1, by omega⟩ l))
      (by simpa [spanV] using hnot)
    rw [twistedHeight_galois σg hL hLout hcout hQpos] at h1
    have h2 := (hμ_hi ⟨i.1, by omega⟩).trans
      (mul_le_mul_of_nonneg_left
        (hμ_mono (b := ⟨p.1, by omega⟩) (Fin.mk_le_mk.mpr (by have := i.isLt; omega)))
        (by norm_num))
    have h3 : Q ^ (δ / n) * μ ⟨p.1, by omega⟩ ≤ (3 / 2 : ℝ) * μ ⟨p.1, by omega⟩ :=
      hgap_μ.trans (h1.trans h2)
    have h4 : Q ^ (δ / n) ≤ 3 / 2 := le_of_mul_le_mul_right h3 (hμ_pos _)
    linarith
  obtain ⟨V, hV_eq⟩ := exists_liftSubmodule_of_galois_invariant (spanV p' (by omega)) hV_gal
  have hV_rank : Module.finrank K V = p' := by
    have h1 := finrank_liftSubmodule (K := K) (E := G) V
    rw [hV_eq] at h1
    dsimp only [spanV] at h1
    rw [← h1]
    change Module.finrank G (Submodule.span G (Set.range
      (v ∘ fun i : Fin p' ↦ (⟨i.1, by omega⟩ : Fin n)))) = p'
    rw [finrank_span_eq_card (hv_li.comp (fun i : Fin p' ↦ (⟨i.1, by omega⟩ : Fin n))
      (fun a b h ↦ Fin.ext (congrArg (Fin.val (n := n)) h))), Fintype.card_fin]
  have hxV : x ∈ V := by
    refine mem_of_liftVec_mem_liftSubmodule (K := K) (E := G) ?_
    rw [hV_eq]
    refine Submodule.span_mono ?_ hjx_mem
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨i.1, by omega⟩, rfl⟩
  exact ⟨G, inferInstance, hNF_G, inferInstance, hGal_G, v, μ, p, V,
    hv_li, hμ_pos, hμ_mono, hμ_hi, hμ_prod, hdelta_hi_s, hgap_μ, hV_eq, hV_rank, hxV⟩

/-- **Exterior Cluster Flag Theorem**: given a nonzero `x ∈ K^n` with `H_Q(x) ≤ Q ^ (-δ)` at a
sufficiently large scale `Q ≥ C_cl * M ^ E_cl`, there exist:
- `v₀ ∈ S`, `1 ≤ p' ≤ n - 1`, `q := n - p'`, `N := extDim n q ≥ 2`,
- a `K`-subspace `V ≤ K^n` of rank `p'` containing `x`,
- its exterior `K`-hyperplane `H ≤ K^N` uniquely characterizing `V`,
- an adapted `K`-basis `e : Fin N → Fin N → K` of `K^N`, and
- positive monotone `ν : Fin N → ℝ` satisfying the top-block gap `ν (N - 1) ≥ Q ^ (δ / n) * ν a`,
  product upper bound, ratio bound `ν a / ν b ≤ Q ^ (q * (n * C_c + 1))`, hyperplane determinant
  upper bound, and uniform cluster lower bound on ALL extensions `F / K`. -/
theorem exists_exterior_cluster_flag.{u}
    {n s : ℕ} (hn : 2 ≤ n) {C_c δ : ℝ} (_hCc : 1 ≤ C_c) (hδ : 0 < δ) :
    ∃ (C_cl E_cl : ℝ), 1 ≤ C_cl ∧ 0 ≤ E_cl ∧
      ∀ (K : Type u) [Field K] [NumberField K]
        (S : Finset (Place K)) (_ : S.card ≤ s)
        (L : Place K → Fin n → Fin n → K) (c : Place K → Fin n → ℝ)
        (M Q : ℝ), 1 ≤ M → C_cl * M ^ E_cl ≤ Q →
        (∀ v, LinearIndependent K (L v)) →
        (∀ v ∉ S, L v = coordForms K n v) →
        (∀ v ∈ S, ∀ i, ∃ j, L v i j = 1) →
        (∀ v ∈ S, ∀ i, twistedHeight (coordForms K n) 0 1 (L v i) ≤ M) →
        (∀ v ∉ S, c v = 0) →
        (∑ v ∈ S, ∑ i : Fin n, c v i = 0) →
        (∑ v ∈ S, ∑ i : Fin n, |c v i| ≤ C_c) →
        ∀ x : Fin n → K, x ≠ 0 → twistedHeight L c Q x ≤ Q ^ (-δ) →
        ∃ (p : Fin (n - 1)),
          let p' := p.1 + 1
          let q := n - p'
          let N := extDim n q
          ∃ (v₀ : Place K) (V : Submodule K (Fin n → K))
            (H : Submodule K (Fin N → K)) (e : Fin N → Fin N → K) (ν : Fin N → ℝ),
          v₀ ∈ S ∧
          2 ≤ N ∧
          Module.finrank K V = p' ∧
          x ∈ V ∧
          Module.finrank K H = N - 1 ∧
          (∀ u : Fin n → K, u ∈ V ↔
            ∀ (ω : Fin q → Fin n → K) (b : Fin q), ω b = u → extPlucker ω ∈ H) ∧
          LinearIndependent K e ∧
          Submodule.span K (Set.range fun i : Fin (N - 1) ↦ e ⟨i.1, by omega⟩) = H ∧
          (∀ a, 0 < ν a) ∧
          Monotone ν ∧
          (∀ a : Fin (N - 1),
            Q ^ (δ / n) * ν ⟨a.1, by omega⟩ ≤ ν ⟨N - 1, by have := a.isLt; omega⟩) ∧
          ∏ a : Fin N, ν a ≤
            (absMinkowskiConst n * ((n.factorial : ℝ) * M ^ n) ^ s) ^
              (n - 1).choose (q - 1) ∧
          (∀ a b : Fin N, ν a / ν b ≤ Q ^ ((q : ℝ) * ((n : ℝ) * C_c + 1))) ∧
          twistedSubspaceDet (wedgeQForms q L) (wedgeQWeights q c) Q H ≤
            ((N - 1).factorial : ℝ) * ((q.factorial : ℝ) * (3 / 2 : ℝ) ^ q) ^ (N - 1) *
              ∏ a : Fin (N - 1), ν ⟨a.1, by omega⟩ ∧
          (∀ (F : Type u) [Field F] [NumberField F] [Algebra K F] (y : Fin N → F),
            y ≠ 0 → ∃ k : Fin N,
              y ∈ liftSubmodule K F
                (Submodule.span K (Set.range fun i : Fin (k.1 + 1) ↦ e ⟨i.1, by omega⟩)) ∧
              extClusterLowerConst n q * ν k ≤
                twistedHeight (liftForms K F (wedgeQForms q L))
                  (liftWeights K F (wedgeQWeights q c)) Q y) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let Rmax : ℝ := 2 + ∑ q ∈ Finset.range n, extClusterRatio n (q + 1)
  have hRmax_ge2 : 2 ≤ Rmax := by
    have hsum_nn : 0 ≤ ∑ q ∈ Finset.range n, extClusterRatio n (q + 1) :=
      Finset.sum_nonneg fun q _ ↦ (zero_lt_one.trans (one_lt_extClusterRatio n (q + 1))).le
    dsimp [Rmax]; linarith
  let C_det : ℝ := (n.factorial : ℝ) * (3 / 2 : ℝ) ^ n * (n.factorial : ℝ) ^ s
  let C_low : ℝ := 2 * (n : ℝ) * ((n.factorial : ℝ) ^ 2) ^ s
  let C_rat : ℝ := absMinkowskiConst n * (n.factorial : ℝ) ^ s * C_low ^ n
  let C_cl : ℝ := max (max 2 (Rmax ^ ((n : ℝ) / δ) + 1))
    (max (C_det ^ (2 / δ) + 1) (C_rat + 1))
  let E_cl : ℝ := (n : ℝ) * s * (2 / δ) + (2 * n * s * (n + 1) : ℝ)
  have hCcl1 : 1 ≤ C_cl := le_trans (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hEcl0 : 0 ≤ E_cl := by positivity
  refine ⟨C_cl, E_cl, hCcl1, hEcl0, ?_⟩
  intro K _ _ S hS_card L c M Q hM1 hQ_ge hL hLout hLnorm hLM hcout hcsum hcabs x hx0 hx_small
  have hQ2 : 2 ≤ Q := by
    have h1 : (2 : ℝ) ≤ C_cl := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : (1 : ℝ) ≤ M ^ E_cl := Real.one_le_rpow hM1 hEcl0
    nlinarith
  have hQ1 : 1 ≤ Q := by linarith
  have hQpos : 0 < Q := by linarith
  have hMpos : 0 < M := by linarith
  have hQx_lt1 : twistedHeight L c Q x < 1 := by
    refine hx_small.trans_lt ?_
    rw [Real.rpow_neg hQpos.le]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) hδ)
  obtain ⟨v₀, hv₀S⟩ := placeSet_nonempty_of_twistedHeight_lt_one hLout hcout hx0 hQx_lt1
  have hQgap_gt_Rmax : Rmax < Q ^ (δ / n) := by
    have hR1 : Rmax ^ ((n : ℝ) / δ) < C_cl := by
      have h1 : Rmax ^ ((n : ℝ) / δ) + 1 ≤ C_cl :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      linarith
    have hR2 : Rmax ^ ((n : ℝ) / δ) < Q :=
      lt_of_lt_of_le hR1 ((le_mul_of_one_le_right (zero_le_one.trans hCcl1)
        (Real.one_le_rpow hM1 hEcl0)).trans hQ_ge)
    have hpow := Real.rpow_lt_rpow (by positivity) hR2 (show 0 < δ / n by positivity)
    rwa [← Real.rpow_mul (by positivity), show ((n : ℝ) / δ) * (δ / n) = 1 by field_simp,
      Real.rpow_one] at hpow
  have hCdet_le : C_det * M ^ (n * s) ≤ Q ^ (δ / 2) := by
    have hCdet_pos : 0 < C_det := by dsimp [C_det]; have := Nat.factorial_pos n; positivity
    have hC_ge : C_det ^ (2 / δ) ≤ C_cl :=
      le_trans (le_trans (by linarith) (le_max_left _ _)) (le_max_right _ _)
    have hE_ge : (n : ℝ) * s * (2 / δ) ≤ E_cl := by
      dsimp [E_cl]; linarith [show (0 : ℝ) ≤ (2 * n * s * (n + 1) : ℝ) by positivity]
    have hpow : (C_det * M ^ (n * s)) ^ (2 / δ) ≤ Q := by
      calc (C_det * M ^ (n * s)) ^ (2 / δ)
          = C_det ^ (2 / δ) * (M ^ (n * s)) ^ (2 / δ) :=
            Real.mul_rpow hCdet_pos.le (pow_nonneg hMpos.le _)
        _ = C_det ^ (2 / δ) * M ^ ((n : ℝ) * s * (2 / δ)) := by
            rw [← Real.rpow_natCast M (n * s), ← Real.rpow_mul hMpos.le]; push_cast; rfl
        _ ≤ C_cl * M ^ E_cl :=
            mul_le_mul hC_ge (Real.rpow_le_rpow_of_exponent_le hM1 hE_ge) (by positivity)
              (zero_le_one.trans hCcl1)
        _ ≤ Q := hQ_ge
    calc C_det * M ^ (n * s)
        = ((C_det * M ^ (n * s)) ^ (2 / δ)) ^ (δ / 2) := by
          rw [← Real.rpow_mul (by positivity), show (2 / δ) * (δ / 2) = 1 by field_simp,
            Real.rpow_one]
      _ ≤ Q ^ (δ / 2) := Real.rpow_le_rpow (by positivity) hpow (by positivity)
  obtain ⟨G, _, hNF_G, _, hGal_G, v, μ, p, V,
      hv_li, hμ_pos, hμ_mono, hμ_hi, hμ_prod, hdelta_hi_s, hgap_μ, hV_eq, hV_rank, hxV⟩ :=
    exists_gap_subspace_minima hn hδ hS_card hM1 hQ2 hL hLout hLnorm hLM hcout hcsum
      hRmax_ge2 hQgap_gt_Rmax hCdet_le hx0 hx_small
  let p' : ℕ := p.1 + 1
  let q : ℕ := n - p'
  let N : ℕ := extDim n q
  have hp'_lt : p' < n := by omega
  have hq_pos : 1 ≤ q := by omega
  have hpq : p' + q = n := by omega
  have hN_ge2 : 2 ≤ N := by
    rw [show N = n.choose q from extDim_eq_choose n q]
    have h1 : n.choose q = (n - 1).choose (q - 1) + (n - 1).choose q := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, show q = (q - 1) + 1 by omega]
      simpa [Nat.sub_add_cancel hq_pos] using Nat.choose_succ_succ (n - 1) (q - 1)
    have hpos1 : 0 < (n - 1).choose (q - 1) := Nat.choose_pos (by omega)
    have hpos2 : 0 < (n - 1).choose q := Nat.choose_pos (by omega)
    omega
  let w₀ : Fin N → Fin N → G := fun a ↦ extPlucker (fun r : Fin q ↦ v (extIdx n q a r))
  let ν₀ : Fin N → ℝ := fun a ↦ ∏ r : Fin q, μ (extIdx n q a r)
  have hν₀_pos (a : Fin N) : 0 < ν₀ a := Finset.prod_pos fun r _ ↦ hμ_pos _
  have hw₀_li : LinearIndependent G w₀ := by
    have hdet_v : (Matrix.of v).det ≠ 0 := det_of_linearIndependent_rows hv_li
    have hdet_w₀ : (Matrix.of w₀).det ≠ 0 := by
      have hmat : Matrix.of w₀ = compoundMat q (Matrix.of v) := by
        ext a b; simp [w₀, extPlucker_apply, compoundMat_apply]
      rw [hmat, det_compoundMat hq_pos (Matrix.of v) hdet_v]
      exact pow_ne_zero _ hdet_v
    exact Matrix.linearIndependent_rows_of_det_ne_zero hdet_w₀
  have hw₀_ht (a : Fin N) :
      twistedHeight (liftForms K G (wedgeQForms q L)) (liftWeights K G (wedgeQWeights q c)) Q
        (w₀ a) ≤ ((q.factorial : ℝ) * (3 / 2 : ℝ) ^ q) * ν₀ a := by
    rw [liftForms_wedgeQForms, liftWeights_wedgeQWeights]
    have h1 := twistedHeight_wedgeQ_extPlucker_le (S := liftPlaces K S)
      (liftForms_linearIndependent (E := G) hL)
      (fun _ hw ↦ liftForms_out hLout hw) (fun _ hw ↦ liftWeights_out hcout hw) hQpos
      (fun r : Fin q ↦ v (extIdx n q a r))
    calc twistedHeight (wedgeQForms q (liftForms K G L))
            (wedgeQWeights q (liftWeights K G c)) Q (w₀ a)
        ≤ (q.factorial : ℝ) * ∏ r : Fin q,
            twistedHeight (liftForms K G L) (liftWeights K G c) Q (v (extIdx n q a r)) := h1
      _ ≤ (q.factorial : ℝ) * ∏ r : Fin q, ((3 / 2 : ℝ) * μ (extIdx n q a r)) := by
          refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
            (fun _ _ ↦ twistedHeight_nonneg hQpos.le _) fun r _ ↦ hμ_hi _) (Nat.cast_nonneg _)
      _ = ((q.factorial : ℝ) * (3 / 2 : ℝ) ^ q) * ν₀ a := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          ring
  let a_top : Fin N := extEquiv n q (topBlock hpq)
  have ha_top_idx (r : Fin q) : (extIdx n q a_top r).1 = p' + r.1 := by
    rw [extIdx_eq]; dsimp only [a_top]; rw [Equiv.symm_apply_apply]
    exact val_ofFinEmbEquiv_symm_topBlock hpq r
  have hidx_le_top (a : Fin N) (r : Fin q) : extIdx n q a r ≤ extIdx n q a_top r := by
    rw [Fin.le_iff_val_le_val, ha_top_idx]
    have hstep : ∀ d : ℕ, (hd : r.1 + d < q) →
        (extIdx n q a r).1 + d ≤ (extIdx n q a ⟨r.1 + d, hd⟩).1 := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hrd
        let i₁ : Fin q := ⟨r.1 + d, by omega⟩
        let i₂ : Fin q := ⟨r.1 + (d + 1), hrd⟩
        have hlt := extIdx_strictMono n q a (show i₁ < i₂ from Fin.mk_lt_mk.mpr (by omega))
        have h1 := ih (by omega)
        have hltv : (extIdx n q a i₁).1 < (extIdx n q a i₂).1 := Fin.lt_def.mp hlt
        dsimp only [i₁, i₂] at hltv
        omega
    have hlast := hstep (q - 1 - r.1) (by omega)
    have hlt_n := (extIdx n q a ⟨r.1 + (q - 1 - r.1), by omega⟩).isLt
    omega
  have htop_dom (a : Fin N) (ha : a ≠ a_top) : Q ^ (δ / n) * ν₀ a ≤ ν₀ a_top := by
    have hne_top : (extEquiv n q).symm a ≠ topBlock hpq := fun h ↦
      ha ((extEquiv n q).symm.injective (by simpa [a_top] using h))
    obtain ⟨j, hj_mem, hj_lt⟩ := exists_lt_of_ne_topBlock hpq hne_top
    obtain ⟨r₀, hr₀⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem ((extEquiv n q).symm a) j).mpr hj_mem
    have h0_le : (extIdx n q a ⟨0, hq_pos⟩).1 ≤ p.1 := by
      have hle : extIdx n q a ⟨0, hq_pos⟩ ≤ extIdx n q a r₀ :=
        (extIdx_strictMono n q a).monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))
      have hr₀_eq : extIdx n q a r₀ = j := by rw [extIdx_eq]; exact hr₀
      have hle_val : (extIdx n q a ⟨0, hq_pos⟩).1 ≤ j.1 := hr₀_eq ▸ Fin.le_iff_val_le_val.mp hle
      omega
    have hr0_gap : Q ^ (δ / n) * μ (extIdx n q a ⟨0, hq_pos⟩) ≤
        μ (extIdx n q a_top ⟨0, hq_pos⟩) := by
      have h1 : μ (extIdx n q a ⟨0, hq_pos⟩) ≤ μ ⟨p.1, by omega⟩ :=
        hμ_mono (Fin.mk_le_mk.mpr h0_le)
      have h2 : extIdx n q a_top ⟨0, hq_pos⟩ = ⟨p', hp'_lt⟩ := Fin.ext (by simp [ha_top_idx])
      rw [h2]
      exact (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hQpos.le _)).trans hgap_μ
    dsimp only [ν₀]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, hq_pos⟩ : Fin q)),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, hq_pos⟩ : Fin q)), ← mul_assoc]
    exact mul_le_mul hr0_gap
      (Finset.prod_le_prod₀ (fun r _ ↦ (hμ_pos _).le) fun r _ ↦ hμ_mono (hidx_le_top a r))
      (Finset.prod_nonneg fun r _ ↦ (hμ_pos _).le) (hμ_pos _).le
  let σ : Equiv.Perm (Fin N) := Tuple.sort ν₀
  let ν : Fin N → ℝ := ν₀ ∘ σ
  let w : Fin N → Fin N → G := w₀ ∘ σ
  have hν_pos (a : Fin N) : 0 < ν a := hν₀_pos (σ a)
  have hν_mono : Monotone ν := Tuple.monotone_sort ν₀
  have hw_li : LinearIndependent G w := hw₀_li.comp σ σ.injective
  have hw_ht (a : Fin N) :
      twistedHeight (liftForms K G (wedgeQForms q L)) (liftWeights K G (wedgeQWeights q c)) Q
        (w a) ≤ ((q.factorial : ℝ) * (3 / 2 : ℝ) ^ q) * ν a := hw₀_ht (σ a)
  have hσ_last : σ ⟨N - 1, by omega⟩ = a_top := by
    by_contra hne
    have hdom := htop_dom (σ ⟨N - 1, by omega⟩) hne
    have hle : ν₀ a_top ≤ ν₀ (σ ⟨N - 1, by omega⟩) := by
      have h1 := hν_mono (show σ.symm a_top ≤ ⟨N - 1, by omega⟩ from
        Fin.le_iff_val_le_val.mpr (by have := (σ.symm a_top).isLt; dsimp; omega))
      simpa [ν] using h1
    have hgt1 : 1 < Q ^ (δ / n) := Real.one_lt_rpow (by linarith) (by positivity)
    nlinarith [hν₀_pos (σ ⟨N - 1, by omega⟩)]
  have hν_top_gap (a : Fin (N - 1)) :
      Q ^ (δ / n) * ν ⟨a.1, Nat.lt_of_lt_of_le a.isLt (Nat.sub_le N 1)⟩ ≤
        ν ⟨N - 1, by have := a.isLt; omega⟩ := by
    have hne : σ ⟨a.1, Nat.lt_of_lt_of_le a.isLt (Nat.sub_le N 1)⟩ ≠ a_top := by
      intro heq
      have := σ.injective (heq.trans hσ_last.symm)
      have hv := congrArg (Fin.val (n := N)) this
      dsimp at hv; have := a.isLt; omega
    simpa [ν, hσ_last] using htop_dom (σ ⟨a.1, Nat.lt_of_lt_of_le a.isLt (Nat.sub_le N 1)⟩) hne
  have hprod_ν_eq : ∏ a : Fin N, ν a = (∏ j : Fin n, μ j) ^ (n - 1).choose (q - 1) := by
    rw [Fintype.prod_equiv σ ν ν₀ (fun _ ↦ rfl)]
    exact prod_extDim_prod hq_pos μ
  have hprod_ν_Mink : ∏ a : Fin N, ν a ≤
      absMinkowskiConst n ^ (n - 1).choose (q - 1) *
        deltaL (fun v ↦ Matrix.of (L v)) ^ (n - 1).choose (q - 1) := by
    rw [hprod_ν_eq, ← mul_pow]
    exact pow_le_pow_left₀ (Finset.prod_nonneg fun j _ ↦ (hμ_pos j).le) hμ_prod _
  have hprod_ν_le : ∏ a : Fin N, ν a ≤
      (absMinkowskiConst n * ((n.factorial : ℝ) * M ^ n) ^ s) ^ (n - 1).choose (q - 1) := by
    rw [hprod_ν_eq]
    refine pow_le_pow_left₀ (Finset.prod_nonneg fun j _ ↦ (hμ_pos j).le) ?_ _
    exact hμ_prod.trans (mul_le_mul_of_nonneg_left hdelta_hi_s (absMinkowskiConst_pos n).le)
  have hsteinitz := steinitz_exterior_lower_bound hq_pos hL hLout hcout hcsum hQpos
    hw_li hν_pos hν_mono hw_ht hprod_ν_Mink
  have hν_top_cut : extClusterRatio n q * ν ⟨N - 2, by omega⟩ < ν ⟨N - 1, by omega⟩ := by
    have hRq_le : extClusterRatio n q < Rmax := by
      have hmem : q - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
      have h1 : extClusterRatio n q ≤ ∑ k ∈ Finset.range n, extClusterRatio n (k + 1) := by
        have h2 := Finset.single_le_sum (f := fun k ↦ extClusterRatio n (k + 1))
          (fun k _ ↦ (zero_lt_one.trans (one_lt_extClusterRatio n (k + 1))).le) hmem
        simpa [Nat.sub_add_cancel hq_pos] using h2
      dsimp [Rmax]; linarith
    have hlt := mul_lt_mul_of_pos_right (hRq_le.trans hQgap_gt_Rmax) (hν_pos ⟨N - 2, by omega⟩)
    exact hlt.trans_le (hν_top_gap ⟨N - 2, by omega⟩)
  obtain ⟨H, e, hH_rank, hH_char, he_li, hH_span_e, hH_det_le, hcluster_lo⟩ :=
    exists_cluster_flag_of_steinitz hpq hq_pos hL hLout hcout hQpos hv_li hV_eq hN_ge2
      hν_pos hν_mono hσ_last hν_top_cut hw_li hw_ht hsteinitz
  have hQ_rat : C_rat * M ^ (n * s + 2 * n * s * n) ≤ Q := by
    have hCrat_le : C_rat ≤ C_cl :=
      le_trans (le_trans (by linarith) (le_max_right _ _)) (le_max_right _ _)
    have hM_exp : M ^ (n * s + 2 * n * s * n) ≤ M ^ E_cl := by
      rw [← Real.rpow_natCast M]
      refine Real.rpow_le_rpow_of_exponent_le hM1 ?_
      have hE1 : (2 * n * s * (n + 1) : ℝ) ≤ E_cl := by
        dsimp [E_cl]
        linarith [show (0 : ℝ) ≤ (n : ℝ) * s * (2 / δ) by positivity]
      have hnat : ((n * s + 2 * n * s * n : ℕ) : ℝ) ≤ (2 * n * s * (n + 1) : ℝ) := by
        push_cast; nlinarith
      exact hnat.trans hE1
    exact (mul_le_mul hCrat_le hM_exp (by positivity) (zero_le_one.trans hCcl1)).trans hQ_ge
  have hν_ratio (a b : Fin N) : ν a / ν b ≤ Q ^ ((q : ℝ) * ((n : ℝ) * C_c + 1)) :=
    ratio_bound_of_minima hn1 hS_card hM1 hQ1 hL hLout hLnorm hLM hcout hcabs hv_li hμ_pos
      hμ_mono hμ_hi
      (hμ_prod.trans (mul_le_mul_of_nonneg_left hdelta_hi_s (absMinkowskiConst_pos n).le))
      hQ_rat a b
  exact ⟨p, v₀, V, H, e, ν, hv₀S, hN_ge2, hV_rank, hxV, hH_rank, hH_char, he_li, hH_span_e,
    hν_pos, hν_mono, hν_top_gap, hprod_ν_le, hν_ratio, hH_det_le, hcluster_lo⟩

end NumberField

end
