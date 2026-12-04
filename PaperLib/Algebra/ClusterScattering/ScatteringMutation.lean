module

public import PaperLib.Algebra.ClusterScattering.TropicalSeed
import PaperLib.Algebra.ClusterScattering.ClusterCone
import Mathlib.Tactic.Linarith

/-!
# Cluster Chambers and $c$-Vector Sign Coherence from Scattering Mutation Invariance

We deduce the Gross–Hacking–Keel–Kontsevich (GHKK) $c$-vector sign-coherence theorem from the
mutation invariance of the canonical cluster scattering diagram (`MutationInvariance`) and the
cluster cone geometry (`ClusterCone`).

For a unimodular skew-symmetrizable matrix `B₀`, strong induction on the mutation word length
`|w|` establishes three coupled invariants for every word `w`:
1. Every $c$-vector `(ySeedAtWord B₀ w).cMatrix i` is sign-coherent.
2. The canonical scattering diagram `canonicalDiagram hB₀ hU L` is constant across the open
   cluster chamber `clusterCone d B₀ w`.
3. Along every facet `clusterFacet d B₀ w i` of the cluster chamber, the wall-crossing
   automorphism of `canonicalDiagram hB₀ hU L` across `absVec ((ySeedAtWord B₀ w).cMatrix i)`
   has nonzero primitive logarithm coefficient.

Finally, passing to `unimodularLiftMatrix B₀` removes the unimodularity hypothesis and yields
`TauCeti.grossHackingKeelKontsevich_signCoherence_proof`.

## Main declarations

- `TauCeti.grossHackingKeelKontsevich_signCoherence_proof`
-/

namespace TauCeti

section ScatteringMutationSection

/-! ### 1. Strong Induction on Mutation Word Length -/

private def ClusterInv {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) (w : List I) : Prop :=
  (ySeedAtWord B₀ w).IsSignCoherent ∧
  (∀ (L : ℕ), 1 ≤ L → ∀ {q₁ q₂ : I → ℚ},
    q₁ ∈ clusterCone d B₀ w → q₂ ∈ clusterCone d B₀ w →
    (hq₁ : ∀ a ∈ primVecs I L, dotQ d a q₁ ≠ 0) →
    (hq₂ : ∀ a ∈ primVecs I L, dotQ d a q₂ ≠ 0) →
    (canonicalDiagram hB₀ hU L).eval (chamberOfPoint (primVecs I L) d hq₁) =
      (canonicalDiagram hB₀ hU L).eval (chamberOfPoint (primVecs I L) d hq₂)) ∧
  (∀ (i : I) (L : ℕ), expDeg (absVec ((ySeedAtWord B₀ w).cMatrix i)) ≤ L →
    ∀ {q₀ : I → ℚ}, q₀ ∈ clusterFacet d B₀ w i →
    (∀ a ∈ primVecs I L,
      a ≠ absVec ((ySeedAtWord B₀ w).cMatrix i) → dotQ d a q₀ ≠ 0) →
    ∀ {σ₁ σ₂ : Chamber (primVecs I L) d},
      Adjacent (primVecs I L) d (absVec ((ySeedAtWord B₀ w).cMatrix i)) σ₁ σ₂ →
      (∀ a ∈ primVecs I L, a ≠ absVec ((ySeedAtWord B₀ w).cMatrix i) →
        σ₁.sign a = decide (0 < dotQ d a q₀)) →
      (logMap (((canonicalDiagram hB₀ hU L).eval σ₁)⁻¹ *
        (canonicalDiagram hB₀ hU L).eval σ₂)).coeff
          (absVec ((ySeedAtWord B₀ w).cMatrix i)) ≠ 0)

private theorem clusterInv_nil {I : Type*} [Fintype I] [DecidableEq I]
    {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) (hU : IsUnit B₀.det) :
    ClusterInv hB₀ hU [] := by
  refine ⟨isSignCoherent_initialYSeed B₀, fun L _ q₁ q₂ hq₁c hq₂c hq₁ hq₂ ↦ ?_,
    fun i L hdeg q₀ _ _ σ₁ σ₂ hadj _ ↦ ?_⟩
  · have hpos : ∀ {q : I → ℚ}, q ∈ clusterCone d B₀ [] → ∀ j : I, 0 < q j :=
      fun {q} hqc j ↦ by
        have h := (mem_clusterCone_iff.mp hqc) j
        rw [ySeedAtWord_nil, weightedDotQ_def] at h
        have hsum : ∑ m : I, (d m : ℚ) * (ratRow (initialYSeed B₀).cMatrix j m) * q m =
            (d j : ℚ) * q j := by
          simp [ratRow_apply, initialYSeed_cMatrix, Matrix.one_apply]
        rw [hsum] at h
        have hdj : (0 : ℚ) < (d j : ℚ) := by exact_mod_cast hB₀.pos j
        nlinarith
    have hch : chamberOfPoint (primVecs I L) d hq₁ = chamberOfPoint (primVecs I L) d hq₂ := by
      apply Chamber.ext; intro a ha
      rw [chamberOfPoint_sign hq₁ ha, chamberOfPoint_sign hq₂ ha]
      simp [dotQ_pos_of_pos_coords hB₀.pos (primVecs_ne_zero a ha) (hpos hq₁c),
        dotQ_pos_of_pos_coords hB₀.pos (primVecs_ne_zero a ha) (hpos hq₂c)]
    rw [hch]
  · have habs : absVec ((ySeedAtWord B₀ []).cMatrix i) = Pi.single i 1 := by
      ext j; by_cases hij : j = i
      · subst hij; simp [absVec_apply, ySeedAtWord_nil, initialYSeed_cMatrix]
      · simp [absVec_apply, ySeedAtWord_nil, initialYSeed_cMatrix, hij, Ne.symm hij]
    rw [habs] at hdeg hadj ⊢
    have hne : (Pi.single i 1 : I → ℕ) ≠ 0 := by
      intro h; have := congr_fun h i; simp at this
    have hL : 1 ≤ L := le_trans (expDeg_pos_of_ne_zero hne) hdeg
    exact logMap_initWall_coeff_single_ne_zero hB₀ hU hL i hadj

private theorem clusterInv_all {I : Type*} [Fintype I] [DecidableEq I] {d : I → ℤ} :
    ∀ n : ℕ, ∀ {B₀ : Matrix I I ℤ} (hB₀ : B₀.IsSkewSymmetrizer d)
      (hU : IsUnit B₀.det) (w : List I), w.length ≤ n → ClusterInv hB₀ hU w := by
  intro n
  induction n with
  | zero =>
    intro B₀ hB₀ hU w hlen
    have hw : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hw; exact clusterInv_nil hB₀ hU
  | succ n ih =>
    intro B₀ hB₀ hU w hlen
    cases w with
    | nil => exact clusterInv_nil hB₀ hU
    | cons k u =>
      classical
      have hu_le : u.length ≤ n := Nat.le_of_succ_le_succ hlen
      let B' := squareMatrixMutation B₀ k
      have hB' : B'.IsSkewSymmetrizer d := hB₀.squareMatrixMutation k
      have hU' : IsUnit B'.det := isUnit_det_squareMatrixMutation hB₀ hU k
      have hBB : squareMatrixMutation B' k = B₀ :=
        squareMatrixMutation_squareMatrixMutation B₀ k
      have hInv' : ClusterInv hB' hU' u := ih hB' hU' u hu_le
      obtain ⟨ε, hε⟩ := exists_ek_sign_of_cone_const hB' hU' u k (hInv'.2.1 1 le_rfl)
      have hC_eq : ∀ i : I, (ySeedAtWord B₀ (k :: u)).cMatrix i =
          mutPrimalByBool B₀ k ε ((ySeedAtWord B' u).cMatrix i) :=
        cMatrix_cons_eq_mutPrimal hB₀ k u
          (fun v hv ↦ ⟨(ih hB' hU' v (le_trans hv.le hu_le)).1,
            (ih hB₀ hU (k :: v) (by simp; omega)).1⟩)
          (fun v hv ↦ exists_ek_sign_of_cone_const hB' hU' v k
            ((ih hB' hU' v (le_trans hv hu_le)).2.1 1 le_rfl))
          ε hε
      let dualMap : (I → ℚ) → (I → ℚ) := if ε then mutDualPosQ B' k else mutDualNegQ B' k
      have hdot_dual : ∀ (i : I) (q : I → ℚ),
          weightedDotQ d (ratRow (ySeedAtWord B₀ (k :: u)).cMatrix i) q =
            weightedDotQ d (ratRow (ySeedAtWord B' u).cMatrix i) (dualMap q) := fun i q ↦ by
        rw [show ratRow (ySeedAtWord B₀ (k :: u)).cMatrix i =
            fun j ↦ (mutPrimalByBool B₀ k ε ((ySeedAtWord B' u).cMatrix i) j : ℚ) from by
          ext j; simp [ratRow_apply, hC_eq i],
          show ratRow (ySeedAtWord B' u).cMatrix i =
            fun j ↦ ((ySeedAtWord B' u).cMatrix i j : ℚ) from by
          ext j; simp [ratRow_apply]]
        cases ε
        · simp only [mutPrimalByBool_false, Bool.false_eq_true, ↓reduceIte, dualMap,
            ← mutPrimalNeg_squareMatrixMutation B₀ k]
          exact weightedDotQ_mutPrimalNeg hB' k ((ySeedAtWord B' u).cMatrix i) q
        · simp only [mutPrimalByBool_true, ↓reduceIte, dualMap,
            ← mutPrimalPos_squareMatrixMutation B₀ k]
          exact weightedDotQ_mutPrimalPos hB' k ((ySeedAtWord B' u).cMatrix i) q
      have hcone_iff : ∀ q : I → ℚ,
          q ∈ clusterCone d B₀ (k :: u) ↔ dualMap q ∈ clusterCone d B' u := fun q ↦ by
        simp only [mem_clusterCone_iff, hdot_dual]
      have hfacet_iff : ∀ (i : I) (q : I → ℚ),
          q ∈ clusterFacet d B₀ (k :: u) i ↔
            dualMap q ∈ clusterFacet d B' u i := fun i q ↦ by
        simp only [mem_clusterFacet_iff, hdot_dual]
      -- Step 1: Sign coherence + boundedness/absVec identity for every `i`.
      have hstep1 : ∀ i : I, IsSignCoherentVec ((ySeedAtWord B₀ (k :: u)).cMatrix i) ∧
          ((ySeedAtWord B' u).cMatrix i ≠ Pi.single k 1 →
            (ySeedAtWord B' u).cMatrix i ≠ -Pi.single k 1 →
            (if ε then boundedPosPred B' k (absVec ((ySeedAtWord B' u).cMatrix i))
              else boundedNegPred B' k (absVec ((ySeedAtWord B' u).cMatrix i))) ∧
            absVec ((ySeedAtWord B₀ (k :: u)).cMatrix i) =
              if ε then natMutPos B' k (absVec ((ySeedAtWord B' u).cMatrix i))
              else natMutNeg B' k (absVec ((ySeedAtWord B' u).cMatrix i))) := by
        intro i
        let c' := (ySeedAtWord B' u).cMatrix i
        let a' := absVec c'
        have hsc' : IsSignCoherentVec c' := hInv'.1 i
        have hc'_ne : c' ≠ 0 := ySeedAtWord_cMatrix_ne_zero B' u i
        have hprim' : IsPrimVec a' := isPrimVec_absVec_cMatrix B' u i
        by_cases hpm : c' = Pi.single k 1 ∨ c' = -Pi.single k 1
        · refine ⟨?_, fun h1 h2 ↦ absurd hpm (by tauto)⟩
          rw [hC_eq i]
          rcases hpm with h1 | h2
          · rw [show (ySeedAtWord B' u).cMatrix i = Pi.single k 1 from h1,
              mutPrimalByBool_single_self (hB₀.apply_self k)]
            exact isSignCoherentVec_neg.mpr (h1 ▸ hsc')
          · rw [show (ySeedAtWord B' u).cMatrix i = -Pi.single k 1 from h2,
              mutPrimalByBool_neg, mutPrimalByBool_single_self (hB₀.apply_self k), neg_neg]
            exact isSignCoherentVec_neg.mp (by rw [← h2]; exact hsc')
        · push Not at hpm
          have ha'_ne : a' ≠ Pi.single k 1 := fun h ↦ by
            rcases (absVec_eq_single_iff hsc').mp h with h1 | h2
            · exact hpm.1 h1
            · exact hpm.2 h2
          obtain ⟨q'₀, hq'₀⟩ := clusterFacet_nonempty hB₀.pos B' u i
          have hq'₀_k := facet_ek_sign_of_cone_ek_sign hB₀.pos B' u hε hpm.1 hpm.2 hq'₀
          let L' : ℕ := expDeg a'
          have hL' : 1 ≤ L' := expDeg_pos_of_ne_zero hprim'.1
          have ha'_mem : a' ∈ primVecs I L' := mem_primVecs.mpr ⟨le_rfl, hprim'⟩
          have hq'₀_a' : dotQ d a' q'₀ = 0 :=
            (dotQ_absVec_eq_zero_iff d hc'_ne hsc' q'₀).mpr (mem_clusterFacet_iff.mp hq'₀).1
          let P : Finset (I → ℚ) :=
            insert (if ε then toRatVec (Pi.single k 1) else -toRatVec (Pi.single k 1))
              ((Finset.univ.erase i).image (ratRow (ySeedAtWord B' u).cMatrix))
          let T : Finset (I → ℚ) := ((primVecs I L').erase a').image toRatVec
          obtain ⟨p'₀, hp'₀_a', hp'₀_P, hp'₀_T⟩ :=
            exists_wall_point_avoiding hB₀.pos hprim'.1 hq'₀_a' P T
              (fun p hp ↦ by
                rcases Finset.mem_insert.mp hp with rfl | hp'
                · have hdk : (0 : ℚ) < (d k : ℚ) := by exact_mod_cast hB₀.pos k
                  cases ε
                  · simp only [Bool.false_eq_true, ↓reduceIte, weightedDotQ_neg_left,
                      weightedDotQ_toRatVec, dotQ_single] at hq'₀_k ⊢; nlinarith
                  · simp only [↓reduceIte, weightedDotQ_toRatVec, dotQ_single] at hq'₀_k ⊢
                    exact (mul_pos hdk hq'₀_k).ne'
                · rcases Finset.mem_image.mp hp' with ⟨r, hr, rfl⟩
                  exact ((mem_clusterFacet_iff.mp hq'₀).2 r
                    (Finset.mem_erase.mp hr).1).ne')
              (fun t ht ↦ by
                rcases Finset.mem_image.mp ht with ⟨b, hb, rfl⟩
                obtain ⟨hbne, hbA⟩ := Finset.mem_erase.mp hb
                exact toRatVec_ne_smul_of_prim hprim' (primVecs_isPrimVec b hbA) hbne)
          have hp'₀_facet : p'₀ ∈ clusterFacet d B' u i := by
            refine mem_clusterFacet_iff.mpr
              ⟨(dotQ_absVec_eq_zero_iff d hc'_ne hsc' p'₀).mp hp'₀_a', fun r hri ↦ ?_⟩
            have h1 := hp'₀_P (ratRow (ySeedAtWord B' u).cMatrix r)
              (Finset.mem_insert_of_mem
                (Finset.mem_image.mpr
                  ⟨r, Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩, rfl⟩))
            exact h1.1 ((mem_clusterFacet_iff.mp hq'₀).2 r hri)
          have hp'₀_ek : if ε then 0 < dotQ d (Pi.single k 1) p'₀
              else dotQ d (Pi.single k 1) p'₀ < 0 := by
            have hdk : (0 : ℚ) < (d k : ℚ) := by exact_mod_cast hB₀.pos k
            have h1 := hp'₀_P _ (Finset.mem_insert_self _ _)
            cases ε
            · simp only [Bool.false_eq_true, ↓reduceIte, weightedDotQ_neg_left,
                weightedDotQ_toRatVec] at hq'₀_k h1 ⊢
              have hpos0 : 0 < -dotQ d (Pi.single k 1) q'₀ := by rw [dotQ_single]; nlinarith
              linarith [h1.1 hpos0]
            · simp only [↓reduceIte, weightedDotQ_toRatVec] at hq'₀_k h1 ⊢
              exact h1.1 (by rw [dotQ_single]; exact mul_pos hdk hq'₀_k)
          have hp'₀_avoid : ∀ b ∈ primVecs I L', b ≠ a' → dotQ d b p'₀ ≠ 0 :=
            fun b hb hba ↦
              hp'₀_T (toRatVec b)
                (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, hb⟩, rfl⟩)
          obtain ⟨q'₁, q'₂, hq'₁_a', hq'₂_a', hstr⟩ :=
            exists_wall_straddle hB₀.pos hprim'.1 hp'₀_a' T (fun t ht ↦ hp'₀_T t ht)
          have hq'₁_ne : ∀ b ∈ primVecs I L', dotQ d b q'₁ ≠ 0 := fun b hb ↦ by
            by_cases hba : b = a'
            · rw [hba]; exact hq'₁_a'.ne'
            · have hs := hstr (toRatVec b)
                (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, hb⟩, rfl⟩)
              rw [weightedDotQ_toRatVec, weightedDotQ_toRatVec, weightedDotQ_toRatVec] at hs
              rcases lt_or_gt_of_ne (hp'₀_avoid b hb hba) with h | h
              · exact (hs.2 h).1.ne
              · exact (hs.1 h).1.ne'
          have hq'₂_ne : ∀ b ∈ primVecs I L', dotQ d b q'₂ ≠ 0 := fun b hb ↦ by
            by_cases hba : b = a'
            · rw [hba]; exact hq'₂_a'.ne
            · have hs := hstr (toRatVec b)
                (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, hb⟩, rfl⟩)
              rw [weightedDotQ_toRatVec, weightedDotQ_toRatVec, weightedDotQ_toRatVec] at hs
              rcases lt_or_gt_of_ne (hp'₀_avoid b hb hba) with h | h
              · exact (hs.2 h).2.ne
              · exact (hs.1 h).2.ne'
          let τ'₁ := chamberOfPoint (primVecs I L') d hq'₁_ne
          let τ'₂ := chamberOfPoint (primVecs I L') d hq'₂_ne
          have hadj' : Adjacent (primVecs I L') d a' τ'₁ τ'₂ := by
            refine ⟨ha'_mem, by rw [chamberOfPoint_sign hq'₁_ne ha'_mem]; simp [hq'₁_a'],
              by rw [chamberOfPoint_sign hq'₂_ne ha'_mem]; simp [not_lt.mpr hq'₂_a'.le],
              fun b hb hba ↦ ?_⟩
            rw [chamberOfPoint_sign hq'₁_ne hb, chamberOfPoint_sign hq'₂_ne hb]
            have hs := hstr (toRatVec b)
              (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, hb⟩, rfl⟩)
            rw [weightedDotQ_toRatVec, weightedDotQ_toRatVec, weightedDotQ_toRatVec] at hs
            rcases lt_or_gt_of_ne (hp'₀_avoid b hb hba) with h | h
            · simp [not_lt.mpr (hs.2 h).1.le, not_lt.mpr (hs.2 h).2.le]
            · simp [(hs.1 h).1, (hs.1 h).2]
          have hsigns' : ∀ b ∈ primVecs I L', b ≠ a' →
              τ'₁.sign b = decide (0 < dotQ d b p'₀) := by
            intro b hb hba
            rw [chamberOfPoint_sign hq'₁_ne hb]
            have hs := hstr (toRatVec b)
              (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, hb⟩, rfl⟩)
            rw [weightedDotQ_toRatVec, weightedDotQ_toRatVec, weightedDotQ_toRatVec] at hs
            rcases lt_or_gt_of_ne (hp'₀_avoid b hb hba) with h | h
            · simp [not_lt.mpr h.le, not_lt.mpr (hs.2 h).1.le]
            · simp [h, (hs.1 h).1]
          have hlog_ne : (logMap (((canonicalDiagram hB' hU' L').eval τ'₁)⁻¹ *
              (canonicalDiagram hB' hU' L').eval τ'₂)).coeff a' ≠ 0 :=
            hInv'.2.2 i L' le_rfl hp'₀_facet hp'₀_avoid hadj' hsigns'
          have hcross_ne : ((canonicalDiagram hB' hU' L').eval τ'₁)⁻¹ *
              (canonicalDiagram hB' hU' L').eval τ'₂ ≠ 1 := fun h1 ↦ by
            rw [h1, logMap_one hB' hU'] at hlog_ne
            exact hlog_ne rfl
          have hτ'₁_ek : τ'₁.sign (Pi.single k 1) = ε := by
            rw [hsigns' (Pi.single k 1) (single_mem_primVecs hL' k) ha'_ne.symm]
            cases ε
            · simp only [Bool.false_eq_true, ↓reduceIte] at hp'₀_ek
              simp [not_lt.mpr hp'₀_ek.le]
            · simp only [↓reduceIte] at hp'₀_ek; simp [hp'₀_ek]
          have hbnd : if ε then boundedPosPred B' k a' else boundedNegPred B' k a' := by
            cases ε
            · simp only [Bool.false_eq_true, ↓reduceIte] at hτ'₁_ek ⊢
              by_contra hnb
              exact hcross_ne (canonicalDiagram_wall_eq_one_of_not_boundedNeg
                hB' hU' k hL' hadj' ha'_ne hτ'₁_ek hnb)
            · simp only [↓reduceIte] at hτ'₁_ek ⊢
              by_contra hnb
              exact hcross_ne (canonicalDiagram_wall_eq_one_of_not_boundedPos
                hB' hU' k hL' hadj' ha'_ne hτ'₁_ek hnb)
          have hC_nat : (ySeedAtWord B₀ (k :: u)).cMatrix i = cVectorSign c' • toIntVec
              (if ε then natMutPos B' k a' else natMutNeg B' k a') := by
            rw [hC_eq i]
            have hc'_eq : (ySeedAtWord B' u).cMatrix i = cVectorSign c' • toIntVec a' :=
              cVec_eq_sign_smul_absVec hc'_ne hsc'
            rw [hc'_eq, mutPrimalByBool_smul]
            congr 1
            cases ε
            · simp only [Bool.false_eq_true, ↓reduceIte] at hbnd ⊢
              simp only [mutPrimalByBool_false, ← mutPrimalNeg_squareMatrixMutation B₀ k]
              exact (toIntVec_natMutNeg hbnd).symm
            · simp only [↓reduceIte] at hbnd ⊢
              simp only [mutPrimalByBool_true, ← mutPrimalPos_squareMatrixMutation B₀ k]
              exact (toIntVec_natMutPos hbnd).symm
          refine ⟨?_, fun _ _ ↦ ⟨hbnd, ?_⟩⟩
          · rw [hC_nat]
            exact isSignCoherentVec_sign_smul_nat _ (cVectorSign_eq_one_or_neg_one c') _
          · rw [hC_nat]
            exact absVec_sign_smul_nat _ (cVectorSign_eq_one_or_neg_one c') _
      -- Step 2: Assemble `ClusterInv hB₀ hU (k :: u)`.
      refine ⟨fun i ↦ (hstep1 i).1, ?_, ?_⟩
      · -- (IH2): Constant across `clusterCone d B₀ (k :: u)`.
        intro L hL q₁ q₂ hq₁c hq₂c hq₁ hq₂
        have hq_ek : ∀ {q : I → ℚ}, q ∈ clusterCone d B₀ (k :: u) →
            if ε then q k < 0 else 0 < q k := fun {q} hqc ↦ by
          have h := hε (dualMap q) ((hcone_iff q).mp hqc)
          cases ε
          · simp only [Bool.false_eq_true, ↓reduceIte, dualMap, mutDualNegQ_apply] at h ⊢
            linarith
          · simp only [↓reduceIte, dualMap, mutDualPosQ_apply] at h ⊢; linarith
        have hsign_ek : ∀ {q : I → ℚ} (hqc : q ∈ clusterCone d B₀ (k :: u))
            (hq : ∀ a ∈ primVecs I L, dotQ d a q ≠ 0),
            (chamberOfPoint (primVecs I L) d hq).sign (Pi.single k 1) = !ε := fun hqc hq ↦ by
          rw [chamberOfPoint_sign hq (single_mem_primVecs hL k), dotQ_single]
          have hdk : (0 : ℚ) < (d k : ℚ) := by exact_mod_cast hB₀.pos k
          have hk := hq_ek hqc
          cases ε
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hk ⊢
            simp [mul_pos hdk hk]
          · simp only [↓reduceIte, Bool.not_true] at hk ⊢
            simp [not_lt.mpr (mul_nonpos_of_nonneg_of_nonpos hdk.le hk.le)]
        let M' := mutScale B' k
        have hML : 1 ≤ M' * L := le_trans hL (le_mutScale_mul B' k L)
        have hperturb : ∀ {q : I → ℚ} (hqc : q ∈ clusterCone d B₀ (k :: u))
            (hq : ∀ a ∈ primVecs I L, dotQ d a q ≠ 0),
            ∃ p : I → ℚ, p ∈ clusterCone d B₀ (k :: u) ∧
              InChamber (primVecs I L) d (chamberOfPoint (primVecs I L) d hq) p ∧
              ∀ a' ∈ primVecs I (M' * L), dotQ d a' (dualMap p) ≠ 0 := by
          intro q hqc hq
          let P : Finset (I → ℚ) :=
            (primVecs I L).image
              (fun a ↦ if 0 < dotQ d a q then toRatVec a else -toRatVec a) ∪
              Finset.univ.image (ratRow (ySeedAtWord B₀ (k :: u)).cMatrix)
          let T : Finset (I → ℚ) := (primVecs I (M' * L)).image
            (fun a' j ↦ ((if ε then mutPrimalPos B' k (toIntVec a') j
              else mutPrimalNeg B' k (toIntVec a') j) : ℚ))
          obtain ⟨p, hpP, hpT⟩ := exists_small_perturb hB₀.pos q P T
            (fun v hv ↦ by
              rcases Finset.mem_union.mp hv with hv1 | hv2
              · rcases Finset.mem_image.mp hv1 with ⟨a, ha, rfl⟩
                by_cases hpos : 0 < dotQ d a q
                · simp only [hpos, ↓reduceIte, weightedDotQ_toRatVec]
                · simp only [hpos, ↓reduceIte, weightedDotQ_neg_left, weightedDotQ_toRatVec]
                  have hlt : dotQ d a q < 0 := lt_of_le_of_ne (not_lt.mp hpos) (hq a ha)
                  linarith
              · rcases Finset.mem_image.mp hv2 with ⟨i, _, rfl⟩
                exact (mem_clusterCone_iff.mp hqc) i)
            (fun t ht ↦ by
              rcases Finset.mem_image.mp ht with ⟨a', ha', rfl⟩
              cases ε
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact mutPrimalNeg_rat_ne_zero (hB'.apply_self k) (primVecs_ne_zero a' ha')
              · simp only [↓reduceIte]
                exact mutPrimalPos_rat_ne_zero (hB'.apply_self k) (primVecs_ne_zero a' ha'))
          refine ⟨p, mem_clusterCone_iff.mpr fun i ↦ hpP _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)),
            fun a ha ↦ ?_, fun a' ha' ↦ ?_⟩
          · rw [chamberOfPoint_sign hq ha]
            have h1 := hpP _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
            by_cases hpos : 0 < dotQ d a q
            · simp only [hpos, ↓reduceIte, weightedDotQ_toRatVec] at h1 ⊢; exact h1
            · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte,
                weightedDotQ_neg_left, weightedDotQ_toRatVec] at h1 ⊢
              linarith
          · have h1 := hpT _ (Finset.mem_image.mpr ⟨a', ha', rfl⟩)
            cases ε
            · simp only [Bool.false_eq_true, ↓reduceIte, dualMap] at h1 ⊢
              rwa [weightedDotQ_mutPrimalNeg_nat hB' k] at h1
            · simp only [↓reduceIte, dualMap] at h1 ⊢
              rwa [weightedDotQ_mutPrimalPos_nat hB' k] at h1
        obtain ⟨p₁, hp₁c, hp₁in, hp₁'⟩ := hperturb hq₁c hq₁
        obtain ⟨p₂, hp₂c, hp₂in, hp₂'⟩ := hperturb hq₂c hq₂
        cases ε
        · exact canonicalDiagram_eval_eq_of_mut_pos_eq hBB hB' hU' hB₀ hU hL
            (hsign_ek hq₁c hq₁) (hsign_ek hq₂c hq₂) hp₁in hp₂in hp₁' hp₂'
            (hInv'.2.1 (M' * L) hML
              ((hcone_iff p₁).mp hp₁c) ((hcone_iff p₂).mp hp₂c) hp₁' hp₂')
        · exact canonicalDiagram_eval_eq_of_mut_neg_eq hBB hB' hU' hB₀ hU hL
            (hsign_ek hq₁c hq₁) (hsign_ek hq₂c hq₂) hp₁in hp₂in hp₁' hp₂'
            (hInv'.2.1 (M' * L) hML
              ((hcone_iff p₁).mp hp₁c) ((hcone_iff p₂).mp hp₂c) hp₁' hp₂')
      · -- (IH3'): Nonzero facet wall-crossing logarithm coefficient.
        intro i L hdeg q₀ hq₀_f hq₀_av σ₁ σ₂ hadj hsigns
        set c := (ySeedAtWord B₀ (k :: u)).cMatrix i
        set a := absVec c
        have hc_ne : c ≠ 0 := ySeedAtWord_cMatrix_ne_zero B₀ (k :: u) i
        have hsc : IsSignCoherentVec c := (hstep1 i).1
        have hprim : IsPrimVec a := isPrimVec_absVec_cMatrix B₀ (k :: u) i
        have hL : 1 ≤ L := le_trans (expDeg_pos_of_ne_zero hprim.1) hdeg
        by_cases ha_ek : a = Pi.single k 1
        · rw [ha_ek] at hadj ⊢
          exact logMap_initWall_coeff_single_ne_zero hB₀ hU hL k hadj
        · set c' := (ySeedAtWord B' u).cMatrix i
          set a' := absVec c'
          have hC_i : c = mutPrimalByBool B₀ k ε c' := hC_eq i
          have hne1 : c' ≠ Pi.single k 1 := fun h1 ↦ by
            apply ha_ek
            have hc1 : c = -Pi.single k 1 := by
              rw [hC_i, h1, mutPrimalByBool_single_self (hB₀.apply_self k)]
            exact (absVec_eq_single_iff hsc).mpr (Or.inr hc1)
          have hne2 : c' ≠ -Pi.single k 1 := fun h2 ↦ by
            apply ha_ek
            have hc2 : c = Pi.single k 1 := by
              rw [hC_i, h2, mutPrimalByBool_neg,
                mutPrimalByBool_single_self (hB₀.apply_self k), neg_neg]
            exact (absVec_eq_single_iff hsc).mpr (Or.inl hc2)
          obtain ⟨hbnd', ha_eq⟩ :
              (if ε then boundedPosPred B' k a' else boundedNegPred B' k a') ∧
              a = (if ε then natMutPos B' k a' else natMutNeg B' k a') :=
            (hstep1 i).2 hne1 hne2
          let M' := mutScale B' k
          have hq'₀_k := facet_ek_sign_of_cone_ek_sign hB₀.pos B' u hε hne1 hne2
            ((hfacet_iff i q₀).mp hq₀_f)
          have hq₀_ek : if ε then dotQ d (Pi.single k 1) q₀ < 0
              else 0 < dotQ d (Pi.single k 1) q₀ := by
            have hdk : (0 : ℚ) < (d k : ℚ) := by exact_mod_cast hB₀.pos k
            rw [dotQ_single]
            cases ε
            · simp only [Bool.false_eq_true, ↓reduceIte, dualMap,
                mutDualNegQ_apply] at hq'₀_k ⊢
              nlinarith
            · simp only [↓reduceIte, dualMap, mutDualPosQ_apply] at hq'₀_k ⊢; nlinarith
          have hσ₁_ek : σ₁.sign (Pi.single k 1) = !ε := by
            rw [hsigns (Pi.single k 1) (single_mem_primVecs hL k) (Ne.symm ha_ek)]
            cases ε
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hq₀_ek ⊢
              simp [hq₀_ek]
            · simp only [↓reduceIte, Bool.not_true] at hq₀_ek ⊢
              simp [not_lt.mpr hq₀_ek.le]
          have hσ₂_ek : σ₂.sign (Pi.single k 1) = !ε := by
            rw [← hadj.2.2.2 (Pi.single k 1) (single_mem_primVecs hL k) (Ne.symm ha_ek)]
            exact hσ₁_ek
          have hq₀_a : dotQ d a q₀ = 0 :=
            (dotQ_absVec_eq_zero_iff d hc_ne hsc q₀).mpr (mem_clusterFacet_iff.mp hq₀_f).1
          let P : Finset (I → ℚ) :=
            ((primVecs I L).erase a).image toRatVec ∪
              (Finset.univ.erase i).image (ratRow (ySeedAtWord B₀ (k :: u)).cMatrix)
          let T : Finset (I → ℚ) := ((primVecs I (M' * L)).erase a').image
            (fun b' j ↦ ((if ε then mutPrimalPos B' k (toIntVec b') j
              else mutPrimalNeg B' k (toIntVec b') j) : ℚ))
          obtain ⟨p₀, hp₀_a, hp₀_P, hp₀_T⟩ :=
            exists_wall_point_avoiding hB₀.pos hprim.1 hq₀_a P T
              (fun p hp ↦ by
                rcases Finset.mem_union.mp hp with hp1 | hp2
                · rcases Finset.mem_image.mp hp1 with ⟨b, hb, rfl⟩
                  obtain ⟨hba, hbA⟩ := Finset.mem_erase.mp hb
                  rw [weightedDotQ_toRatVec]; exact hq₀_av b hbA hba
                · rcases Finset.mem_image.mp hp2 with ⟨r, hr, rfl⟩
                  exact ((mem_clusterFacet_iff.mp hq₀_f).2 r
                    (Finset.mem_erase.mp hr).1).ne')
              (fun t ht ↦ by
                rcases Finset.mem_image.mp ht with ⟨b', hb', rfl⟩
                obtain ⟨hb'ne, hb'A⟩ := Finset.mem_erase.mp hb'
                cases ε
                · simp only [Bool.false_eq_true, ↓reduceIte] at hbnd' ha_eq ⊢
                  exact mutPrimalNeg_rat_ne_smul (hB'.apply_self k) hprim ha_ek
                    (primVecs_isPrimVec b' hb'A) (fun _ ↦ by
                      rw [ha_eq, natMutNeg_involutive (hB'.apply_self k) hbnd']
                      exact hb'ne)
                · simp only [↓reduceIte] at hbnd' ha_eq ⊢
                  exact mutPrimalPos_rat_ne_smul (hB'.apply_self k) hprim ha_ek
                    (primVecs_isPrimVec b' hb'A) (fun _ ↦ by
                      rw [ha_eq, natMutPos_involutive (hB'.apply_self k) hbnd']
                      exact hb'ne))
          have hp₀_facet : p₀ ∈ clusterFacet d B₀ (k :: u) i := by
            refine mem_clusterFacet_iff.mpr
              ⟨(dotQ_absVec_eq_zero_iff d hc_ne hsc p₀).mp hp₀_a, fun r hri ↦ ?_⟩
            exact (hp₀_P _ (Finset.mem_union_right _
              (Finset.mem_image.mpr
                ⟨r, Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩, rfl⟩))).1
              ((mem_clusterFacet_iff.mp hq₀_f).2 r hri)
          have hp₀_avL : ∀ b ∈ primVecs I L, b ≠ a →
              (0 < dotQ d b q₀ → 0 < dotQ d b p₀) ∧
              (dotQ d b q₀ < 0 → dotQ d b p₀ < 0) :=
            fun b hb hba ↦ hp₀_P (toRatVec b) (Finset.mem_union_left _
              (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, hb⟩, rfl⟩))
          have hp'₀_av : ∀ b' ∈ primVecs I (M' * L), b' ≠ a' →
              dotQ d b' (dualMap p₀) ≠ 0 := by
            intro b' hb' hb'ne
            have h1 := hp₀_T _
              (Finset.mem_image.mpr ⟨b', Finset.mem_erase.mpr ⟨hb'ne, hb'⟩, rfl⟩)
            cases ε
            · simp only [Bool.false_eq_true, ↓reduceIte, dualMap] at h1 ⊢
              rwa [weightedDotQ_mutPrimalNeg_nat hB' k] at h1
            · simp only [↓reduceIte, dualMap] at h1 ⊢
              rwa [weightedDotQ_mutPrimalPos_nat hB' k] at h1
          let Q : Finset (I → ℚ) := ((primVecs I L).erase a).image toRatVec ∪ T
          obtain ⟨q₁, q₂, hq₁_a, hq₂_a, hstr⟩ :=
            exists_wall_straddle hB₀.pos hprim.1 hp₀_a Q
              (fun t ht ↦ by
                rcases Finset.mem_union.mp ht with ht1 | ht2
                · rcases Finset.mem_image.mp ht1 with ⟨b, hb, rfl⟩
                  obtain ⟨hba, hbA⟩ := Finset.mem_erase.mp hb
                  rw [weightedDotQ_toRatVec]
                  rcases lt_or_gt_of_ne (hq₀_av b hbA hba) with h | h
                  · exact ((hp₀_avL b hbA hba).2 h).ne
                  · exact ((hp₀_avL b hbA hba).1 h).ne'
                · exact hp₀_T t ht2)
          have hq₁_in : InChamber (primVecs I L) d σ₁ q₁ := fun b hb ↦ by
            by_cases hba : b = a
            · subst hba; rw [hadj.2.1]; simp [hq₁_a]
            · rw [hsigns b hb hba]
              have hs := hstr (toRatVec b) (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, hb⟩, rfl⟩))
              rw [weightedDotQ_toRatVec, weightedDotQ_toRatVec, weightedDotQ_toRatVec] at hs
              rcases lt_or_gt_of_ne (hq₀_av b hb hba) with h | h
              · simp [not_lt.mpr h.le, (hs.2 ((hp₀_avL b hb hba).2 h)).1]
              · simp [h, (hs.1 ((hp₀_avL b hb hba).1 h)).1]
          have hq₂_in : InChamber (primVecs I L) d σ₂ q₂ := fun b hb ↦ by
            by_cases hba : b = a
            · subst hba; rw [hadj.2.2.1]; simp [hq₂_a]
            · rw [← hadj.2.2.2 b hb hba, hsigns b hb hba]
              have hs := hstr (toRatVec b) (Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hba, hb⟩, rfl⟩))
              rw [weightedDotQ_toRatVec, weightedDotQ_toRatVec, weightedDotQ_toRatVec] at hs
              rcases lt_or_gt_of_ne (hq₀_av b hb hba) with h | h
              · simp [not_lt.mpr h.le, (hs.2 ((hp₀_avL b hb hba).2 h)).2]
              · simp [h, (hs.1 ((hp₀_avL b hb hba).1 h)).2]
          have hdot_a' : ∀ q : I → ℚ, dotQ d a' (dualMap q) = dotQ d a q := fun q ↦ by
            cases ε
            · simp only [Bool.false_eq_true, ↓reduceIte, dualMap] at hbnd' ha_eq ⊢
              have hb_a : boundedNegPred B' k a := by
                rw [ha_eq]; exact natMutNeg_boundedNegPred (hB'.apply_self k) hbnd'
              have hinv : natMutNeg B' k a = a' := by
                rw [ha_eq]; exact natMutNeg_involutive (hB'.apply_self k) hbnd'
              rw [← hinv]; exact dotQ_natMutNeg hB' k hb_a q
            · simp only [↓reduceIte, dualMap] at hbnd' ha_eq ⊢
              have hb_a : boundedPosPred B' k a := by
                rw [ha_eq]; exact natMutPos_boundedPosPred (hB'.apply_self k) hbnd'
              have hinv : natMutPos B' k a = a' := by
                rw [ha_eq]; exact natMutPos_involutive (hB'.apply_self k) hbnd'
              rw [← hinv]; exact dotQ_natMutPos hB' k hb_a q
          have hstr' : ∀ b' ∈ primVecs I (M' * L), b' ≠ a' →
              (0 < dotQ d b' (dualMap p₀) →
                0 < dotQ d b' (dualMap q₁) ∧ 0 < dotQ d b' (dualMap q₂)) ∧
              (dotQ d b' (dualMap p₀) < 0 →
                dotQ d b' (dualMap q₁) < 0 ∧ dotQ d b' (dualMap q₂) < 0) := by
            intro b' hb' hb'ne
            have hs := hstr _ (Finset.mem_union_right _
              (Finset.mem_image.mpr ⟨b', Finset.mem_erase.mpr ⟨hb'ne, hb'⟩, rfl⟩))
            cases ε
            · simp only [Bool.false_eq_true, ↓reduceIte, dualMap] at hs ⊢
              rwa [weightedDotQ_mutPrimalNeg_nat hB' k, weightedDotQ_mutPrimalNeg_nat hB' k,
                weightedDotQ_mutPrimalNeg_nat hB' k] at hs
            · simp only [↓reduceIte, dualMap] at hs ⊢
              rwa [weightedDotQ_mutPrimalPos_nat hB' k, weightedDotQ_mutPrimalPos_nat hB' k,
                weightedDotQ_mutPrimalPos_nat hB' k] at hs
          have hq'₁_ne : ∀ b' ∈ primVecs I (M' * L), dotQ d b' (dualMap q₁) ≠ 0 :=
            fun b' hb' ↦ by
              by_cases hb'ne : b' = a'
              · rw [hb'ne, hdot_a']; exact hq₁_a.ne'
              · rcases lt_or_gt_of_ne (hp'₀_av b' hb' hb'ne) with h | h
                · exact ((hstr' b' hb' hb'ne).2 h).1.ne
                · exact ((hstr' b' hb' hb'ne).1 h).1.ne'
          have hq'₂_ne : ∀ b' ∈ primVecs I (M' * L), dotQ d b' (dualMap q₂) ≠ 0 :=
            fun b' hb' ↦ by
              by_cases hb'ne : b' = a'
              · rw [hb'ne, hdot_a']; exact hq₂_a.ne
              · rcases lt_or_gt_of_ne (hp'₀_av b' hb' hb'ne) with h | h
                · exact ((hstr' b' hb' hb'ne).2 h).2.ne
                · exact ((hstr' b' hb' hb'ne).1 h).2.ne'
          have ha'_deg : expDeg a' ≤ M' * L := by
            cases ε
            · simp only [Bool.false_eq_true, ↓reduceIte] at hbnd' ha_eq
              have hb_a : boundedNegPred B' k a := by
                rw [ha_eq]; exact natMutNeg_boundedNegPred (hB'.apply_self k) hbnd'
              have hinv : natMutNeg B' k a = a' := by
                rw [ha_eq]; exact natMutNeg_involutive (hB'.apply_self k) hbnd'
              rw [← hinv]
              exact le_trans (expDeg_natMutNeg_le hb_a) (Nat.mul_le_mul_left M' hdeg)
            · simp only [↓reduceIte] at hbnd' ha_eq
              have hb_a : boundedPosPred B' k a := by
                rw [ha_eq]; exact natMutPos_boundedPosPred (hB'.apply_self k) hbnd'
              have hinv : natMutPos B' k a = a' := by
                rw [ha_eq]; exact natMutPos_involutive (hB'.apply_self k) hbnd'
              rw [← hinv]
              exact le_trans (expDeg_natMutPos_le hb_a) (Nat.mul_le_mul_left M' hdeg)
          have ha'_mem : a' ∈ primVecs I (M' * L) :=
            mem_primVecs.mpr ⟨ha'_deg, isPrimVec_absVec_cMatrix B' u i⟩
          let τ'₁ := chamberOfPoint (primVecs I (M' * L)) d hq'₁_ne
          let τ'₂ := chamberOfPoint (primVecs I (M' * L)) d hq'₂_ne
          have hadj' : Adjacent (primVecs I (M' * L)) d a' τ'₁ τ'₂ := by
            refine ⟨ha'_mem,
              by rw [chamberOfPoint_sign hq'₁_ne ha'_mem, hdot_a']; simp [hq₁_a],
              by rw [chamberOfPoint_sign hq'₂_ne ha'_mem, hdot_a']; simp [not_lt.mpr hq₂_a.le],
              fun b' hb' hb'ne ↦ ?_⟩
            rw [chamberOfPoint_sign hq'₁_ne hb', chamberOfPoint_sign hq'₂_ne hb']
            rcases lt_or_gt_of_ne (hp'₀_av b' hb' hb'ne) with h | h
            · simp [not_lt.mpr ((hstr' b' hb' hb'ne).2 h).1.le,
                not_lt.mpr ((hstr' b' hb' hb'ne).2 h).2.le]
            · simp [((hstr' b' hb' hb'ne).1 h).1, ((hstr' b' hb' hb'ne).1 h).2]
          have hsigns' : ∀ b' ∈ primVecs I (M' * L), b' ≠ a' →
              τ'₁.sign b' = decide (0 < dotQ d b' (dualMap p₀)) := fun b' hb' hb'ne ↦ by
            rw [chamberOfPoint_sign hq'₁_ne hb']
            rcases lt_or_gt_of_ne (hp'₀_av b' hb' hb'ne) with h | h
            · simp [not_lt.mpr h.le, not_lt.mpr ((hstr' b' hb' hb'ne).2 h).1.le]
            · simp [h, ((hstr' b' hb' hb'ne).1 h).1]
          have hne' := hInv'.2.2 i (M' * L) ha'_deg ((hfacet_iff i p₀).mp hp₀_facet) hp'₀_av
            hadj' hsigns'
          cases ε
          · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
              at hbnd' ha_eq hσ₁_ek hσ₂_ek
            have hb_a : boundedNegPred B' k a := by
              rw [ha_eq]; exact natMutNeg_boundedNegPred (hB'.apply_self k) hbnd'
            have hinv : natMutNeg B' k a = a' := by
              rw [ha_eq]; exact natMutNeg_involutive (hB'.apply_self k) hbnd'
            rw [logMap_crossing_of_mut_pos hBB hB' hU' hB₀ hU hL hσ₁_ek hσ₂_ek
              hq₁_in hq₂_in hq'₁_ne hq'₂_ne, mutLieNeg_coeff]
            simp only [hdeg, hb_a, and_self, ↓reduceIte, hinv]
            exact hne'
          · simp only [↓reduceIte, Bool.not_true] at hbnd' ha_eq hσ₁_ek hσ₂_ek
            have hb_a : boundedPosPred B' k a := by
              rw [ha_eq]; exact natMutPos_boundedPosPred (hB'.apply_self k) hbnd'
            have hinv : natMutPos B' k a = a' := by
              rw [ha_eq]; exact natMutPos_involutive (hB'.apply_self k) hbnd'
            rw [logMap_crossing_of_mut_neg hBB hB' hU' hB₀ hU hL hσ₁_ek hσ₂_ek
              hq₁_in hq₂_in hq'₁_ne hq'₂_ne, mutLiePos_coeff]
            simp only [hdeg, hb_a, and_self, ↓reduceIte, hinv]
            exact hne'

/-! ### 2. Proof of Gross–Hacking–Keel–Kontsevich $c$-Vector Sign Coherence -/

public section

/-- Pure-proof under standard Lean axioms of the Gross–Hacking–Keel–Kontsevich $c$-vector
sign-coherence theorem for
arbitrary skew-symmetrizable square integer exchange matrices on finite index sets. -/
theorem grossHackingKeelKontsevich_signCoherence_proof.{u}
    {I : Type u} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {d : I → ℤ}
    (hB₀ : B₀.IsSkewSymmetrizer d) : HasSignCoherentYSeedPattern B₀ := by
  apply hasSignCoherentYSeedPattern_of_unimodularLift
  rw [hasSignCoherentYSeedPattern_iff_forall_word]
  intro w
  exact (clusterInv_all w.length (isSkewSymmetrizer_unimodularLiftMatrix hB₀)
    (isUnit_det_unimodularLiftMatrix B₀) w le_rfl).1

end

end ScatteringMutationSection

end TauCeti
