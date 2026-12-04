module

public import PaperLib.AlgebraicGeometry.MinimalModelProgram.ZariskiDecomposition.Basic

/-!
# Bădescu's Iterative Existence, Automatic `ℚ`-Rationality, and Blowup Witnesses

This module proves existence and uniqueness of relative and orthogonal global Fujita–Zariski
decompositions on finite negative-definite subsets via Bădescu's upward iteration, establishes
scalar-extension invariance and automatic `ℚ`-rationality of real Zariski decompositions for
`RatWeilDivisor`s via Schur-complement transfer of negative definiteness and principal-submatrix
uniqueness, and exhibits explicit blowup separation and `[Nontrivial]` witnesses on `Fin 2`.

## Main declarations

- `Matrix.existsUnique_isRelZariskiDecomp_finset`,
  `Matrix.existsUnique_isZariskiDecomp_of_orthogonal`,
  `Matrix.existsUnique_isZariskiDecomp_of_finite`: Bădescu's upward iterative existence and
  uniqueness of relative and global Zariski decompositions.
- `Matrix.isBilinNefOn_mapRange_iff`, `Matrix.isBilinNef_mapRange_iff`,
  `Matrix.isNegDefOn_map_iff`, `Matrix.isZariskiDecomp_mapRange_iff`,
  `Matrix.exists_isZariskiDecomp_mapRange_iff`, `Matrix.eq_mapRange_of_isZariskiDecomp`:
  scalar-extension invariance and descent of Zariski decompositions along strictly monotone
  ordered-field homomorphisms.
- `AlgebraicGeometry.isZariskiDecomp_toRealWeilDivisor_iff`,
  `AlgebraicGeometry.exists_isZariskiDecomp_toReal_iff`,
  `AlgebraicGeometry.eq_toRealWeilDivisor_of_isZariskiDecomp`: automatic `ℚ`-rationality
  of real Zariski decompositions on `RatWeilDivisor` and `RealWeilDivisor`.
- `Matrix.blowupZariskiDivisor`, `Matrix.blowupNoZariskiDivisor`,
  `Matrix.isZariskiDecomp_blowupHyperbolic`, `Matrix.unique_isZariskiDecomp_blowupHyperbolic`,
  `Matrix.not_exists_isZariskiDecomp_blowupHyperbolic`,
  `Matrix.exists_isBilinNef_and_not_isBilinNef_rat`,
  `Matrix.exists_isBilinNef_and_not_isBilinNef_real`,
  `Matrix.exists_isZariskiDecomp_and_not_exists_rat`,
  `Matrix.exists_isZariskiDecomp_and_not_exists_real`,
  `Matrix.exists_isRelZariskiDecomp_and_not_rat`: explicit blowup separation and `[Nontrivial]`
  witnesses on `Fin 2`.
-/

@[expose] public section

/-! ### Part 4: Bădescu's Iterative Existence and Automatic `ℚ`-Rationality -/

namespace Matrix

section BadescuExistence
variable {ι 𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]

/-- **Bădescu's upward iterative existence and uniqueness of relative Zariski decompositions**: on
any finite subset `S : Finset ι` where `A` is negative definite and off-diagonally nonnegative over
a linearly ordered field `𝕜`, every divisor `D : ι →₀ 𝕜` admits a unique Zariski decomposition
`(P, N)` relative to `(S : Set ι)`. -/
theorem existsUnique_isRelZariskiDecomp_finset {A : Matrix ι ι 𝕜} (hOff : A.IsOffDiagNonneg)
    {S : Finset ι} (hNeg : A.IsNegDefOn (S : Set ι)) (D : ι →₀ 𝕜) :
    ∃! p : (ι →₀ 𝕜) × (ι →₀ 𝕜), A.IsRelZariskiDecomp (S : Set ι) D p.1 p.2 := by
  classical
  have hex : ∀ (k : ℕ) (T : Finset ι) (N : ι →₀ 𝕜),
      T ⊆ S → S.card - T.card = k → (N.support : Set ι) ⊆ (T : Set ι) → 0 ≤ N →
      (∀ t ∈ T, A.finsuppBilin (D - N) (Finsupp.single t 1) = 0) →
      ∃ P N' : ι →₀ 𝕜, A.IsRelZariskiDecomp (S : Set ι) D P N' := fun k ↦
    Nat.strong_induction_on k fun k ih T N hTS hk hNsupp hN0 hOrthT ↦ by
      let P₀ : ι →₀ 𝕜 := D - N
      let U : Finset ι := S.filter fun i ↦ A.finsuppBilin P₀ (Finsupp.single i 1) < 0
      rcases U.eq_empty_or_nonempty with hU_empty | ⟨u, huU⟩
      · have hP₀_nef : A.IsBilinNefOn (S : Set ι) P₀ := fun i hiS ↦ not_lt.mp fun hlt ↦
          (hU_empty ▸ Finset.notMem_empty i) (Finset.mem_filter.mpr ⟨hiS, hlt⟩)
        have hNS : (N.support : Set ι) ⊆ (S : Set ι) :=
          Set.Subset.trans hNsupp (Finset.coe_subset.mpr hTS)
        exact ⟨P₀, N, (sub_add_cancel D N).symm, hP₀_nef, hN0, hNS, hNeg.mono hNS,
          fun i hiN ↦ hOrthT i (hNsupp hiN)⟩
      · have hu_not_T : u ∉ T := fun huT ↦ (Finset.mem_filter.mp huU).2.ne (hOrthT u huT)
        let T' : Finset ι := T ∪ U
        have hT'S : T' ⊆ S := Finset.union_subset hTS (Finset.filter_subset _ S)
        have hcard_lt : T.card < T'.card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_union_left, fun hEq ↦ hu_not_T (hEq ▸ Finset.mem_union_right T huU)⟩)
        have hk' : S.card - T'.card < k :=
          hk ▸ Nat.sub_lt_sub_left (lt_of_lt_of_le hcard_lt (Finset.card_le_card hT'S)) hcard_lt
        have hsol := hNeg.existsUnique_supported_finsuppBilin_eq (Finset.coe_subset.mpr hT'S)
          (fun t ↦ A.finsuppBilin P₀ (Finsupp.single t 1))
        obtain ⟨δ, ⟨hδ_supp, hδ_eq⟩, -⟩ := hsol.1
        have hb_nonpos : ∀ t ∈ T', A.finsuppBilin P₀ (Finsupp.single t 1) ≤ 0 := fun t ht ↦
          (Finset.mem_union.mp ht).elim (fun htT ↦ (hOrthT t htT).le)
            (fun htU ↦ (Finset.mem_filter.mp htU).2.le)
        have hδ0 : 0 ≤ δ := hsol.2 hOff hb_nonpos δ hδ_supp hδ_eq
        have hN'supp : ((N + δ).support : Set ι) ⊆ (T' : Set ι) := by
          refine Set.Subset.trans (mod_cast Finsupp.support_add) ?_
          rw [Finset.coe_union]
          exact Set.union_subset
            (Set.Subset.trans hNsupp (Finset.coe_subset.mpr Finset.subset_union_left)) hδ_supp
        exact ih (S.card - T'.card) hk' T' (N + δ) hT'S rfl hN'supp (add_nonneg hN0 hδ0) fun t ht ↦
          by rw [sub_add_eq_sub_sub, map_sub, LinearMap.sub_apply, hδ_eq t ht, sub_self]
  obtain ⟨P, N, hPN⟩ := hex S.card ∅ 0 (Finset.empty_subset S) (by simp) (by simp) le_rfl (by simp)
  exact ⟨(P, N), hPN, fun p hp ↦ Prod.ext (hp.unique hPN hOff).1 (hp.unique hPN hOff).2⟩

/-- **Global Zariski decomposition on orthogonal negative-definite blocks**: if `S : Finset ι` is a
finite negative-definite subset orthogonal to `ι \ S` (`A i j = 0` for `i ∈ S` and `j ∉ S`) and `D`
pairs nonnegatively with all basis elements outside `S`, then `D` admits a unique global Zariski
decomposition `(P, N)`. -/
theorem existsUnique_isZariskiDecomp_of_orthogonal {A : Matrix ι ι 𝕜} (hOff : A.IsOffDiagNonneg)
    {S : Finset ι} (hNeg : A.IsNegDefOn (S : Set ι)) (hOrth : ∀ i ∈ S, ∀ j ∉ S, A i j = 0)
    {D : ι →₀ 𝕜} (hOut : ∀ j ∉ S, 0 ≤ A.finsuppBilin D (Finsupp.single j 1)) :
    ∃! p : (ι →₀ 𝕜) × (ι →₀ 𝕜), A.IsZariskiDecomp D p.1 p.2 := by
  classical
  obtain ⟨⟨P, N⟩, hRel, -⟩ := existsUnique_isRelZariskiDecomp_finset hOff hNeg D
  dsimp only at hRel
  have hP_nef : A.IsBilinNef P := isBilinNef_iff.mpr fun j ↦ by
    by_cases hjS : j ∈ S
    · exact hRel.isBilinNefOn.apply hjS
    · have hNj : A.finsuppBilin N (Finsupp.single j 1) = 0 := by
        rw [finsuppBilin_single_right, Finsupp.sum]
        exact Finset.sum_eq_zero fun i hi ↦ by rw [hOrth i (hRel.support_subset hi) j hjS, mul_zero]
      rw [← hRel.sub_eq_left, map_sub, LinearMap.sub_apply, hNj, sub_zero]
      exact hOut j hjS
  have hGlob : A.IsZariskiDecomp D P N := hRel.isZariskiDecomp_of_isBilinNef hP_nef
  exact ⟨(P, N), hGlob, fun p hp ↦ Prod.ext (hp.unique hGlob hOff).1 (hp.unique hGlob hOff).2⟩

/-- **Global Zariski decomposition on finite negative-definite lattices**: if `[Finite ι]` and `A`
is off-diagonally nonnegative and globally negative definite on `Set.univ`, then every divisor
`D : ι →₀ 𝕜` admits a unique global Zariski decomposition `(P, N)`. -/
theorem existsUnique_isZariskiDecomp_of_finite [Finite ι] {A : Matrix ι ι 𝕜}
    (hOff : A.IsOffDiagNonneg) (hNeg : A.IsNegDefOn Set.univ) (D : ι →₀ 𝕜) :
    ∃! p : (ι →₀ 𝕜) × (ι →₀ 𝕜), A.IsZariskiDecomp D p.1 p.2 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  exact existsUnique_isZariskiDecomp_of_orthogonal hOff (S := Finset.univ)
    (by simpa only [Finset.coe_univ] using hNeg)
    (fun _ _ _ hj ↦ (hj (Finset.mem_univ _)).elim)
    (fun _ hj ↦ (hj (Finset.mem_univ _)).elim)

end BadescuExistence

section ScalarExtension

private lemma sum_subtype_ne_add {τ R : Type*} [Fintype τ] [DecidableEq τ] [AddCommMonoid R]
    (i₀ : τ) (g : τ → R) :
    g i₀ + ∑ j : { j : τ // j ≠ i₀ }, g j.val = ∑ i : τ, g i := by
  have hsub : (∑ j : { j : τ // j ≠ i₀ }, g j.val) = ∑ i ∈ Finset.univ.erase i₀, g i := by
    refine (Finset.sum_subtype (Finset.univ.erase i₀) (fun i ↦ ?_) g).symm
    simp [and_comm]
  rw [hsub, Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]

private lemma schur_quad_decomp {τ K : Type*} [Fintype τ] [DecidableEq τ] [Field K]
    (N : Matrix τ τ K) (hSymm : ∀ i j, N i j = N j i) (i₀ : τ) (hd : N i₀ i₀ ≠ 0) (x : τ → K) :
    x ⬝ᵥ (N *ᵥ x) =
      N i₀ i₀ * (x i₀ + ∑ j : { j : τ // j ≠ i₀ }, (N i₀ j.val / N i₀ i₀) * x j.val) ^ 2 +
        (fun j : { j : τ // j ≠ i₀ } ↦ x j.val) ⬝ᵥ
          ((Matrix.of fun j l : { j : τ // j ≠ i₀ } ↦
            N j.val l.val - N j.val i₀ * N i₀ l.val / N i₀ i₀) *ᵥ
            (fun j : { j : τ // j ≠ i₀ } ↦ x j.val)) := by
  let d : K := N i₀ i₀
  let S₁ : K := ∑ j : { j : τ // j ≠ i₀ }, N i₀ j.val * x j.val
  let Q : K := ∑ j : { j : τ // j ≠ i₀ }, ∑ l : { j : τ // j ≠ i₀ },
    x j.val * (N j.val l.val * x l.val)
  have hS₁' : (∑ j : { j : τ // j ≠ i₀ }, x j.val * N j.val i₀) = S₁ :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hSymm j.val i₀, mul_comm]
  have hlhs : x ⬝ᵥ (N *ᵥ x) = d * x i₀ ^ 2 + 2 * x i₀ * S₁ + Q := by
    simp only [dotProduct, mulVec]
    rw [← sum_subtype_ne_add i₀]
    have hrow0 : (∑ l : τ, N i₀ l * x l) = d * x i₀ + S₁ := by rw [← sum_subtype_ne_add i₀]
    have hrows : (∑ j : { j : τ // j ≠ i₀ }, x j.val * ∑ l : τ, N j.val l * x l) =
        x i₀ * S₁ + Q := by
      have h1 : ∀ j : { j : τ // j ≠ i₀ },
          x j.val * (∑ l : τ, N j.val l * x l) =
            (x j.val * N j.val i₀) * x i₀ +
              ∑ l : { j : τ // j ≠ i₀ }, x j.val * (N j.val l.val * x l.val) := fun j ↦ by
        rw [← sum_subtype_ne_add i₀, mul_add, Finset.mul_sum]; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hS₁']; ring
    rw [hrow0, hrows]; ring
  have hdiv : (∑ j : { j : τ // j ≠ i₀ }, (N i₀ j.val / d) * x j.val) = S₁ / d := by
    simp only [S₁, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hrhs2 :
      (fun j : { j : τ // j ≠ i₀ } ↦ x j.val) ⬝ᵥ
        ((Matrix.of fun j l : { j : τ // j ≠ i₀ } ↦
          N j.val l.val - N j.val i₀ * N i₀ l.val / d) *ᵥ
          (fun j : { j : τ // j ≠ i₀ } ↦ x j.val)) = Q - S₁ * (S₁ / d) := by
    simp only [dotProduct, mulVec, of_apply]
    have hinner : ∀ j : { j : τ // j ≠ i₀ },
        x j.val * (∑ l : { j : τ // j ≠ i₀ },
          (N j.val l.val - N j.val i₀ * N i₀ l.val / d) * x l.val) =
          (∑ l : { j : τ // j ≠ i₀ }, x j.val * (N j.val l.val * x l.val)) -
            (x j.val * N j.val i₀) * (S₁ / d) := fun j ↦ by
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
      congr 1; rw [← hdiv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.sum_mul, hS₁']
    rfl
  have hd1 : d * (S₁ / d) = S₁ := mul_div_cancel₀ S₁ hd
  change x ⬝ᵥ (N *ᵥ x) =
    d * (x i₀ + ∑ j : { j : τ // j ≠ i₀ }, (N i₀ j.val / d) * x j.val) ^ 2 + _
  rw [hlhs, hdiv, hrhs2]
  calc
    d * x i₀ ^ 2 + 2 * x i₀ * S₁ + Q
      = d * x i₀ ^ 2 + 2 * x i₀ * (d * (S₁ / d)) + (d * (S₁ / d)) * (S₁ / d) +
          (Q - S₁ * (S₁ / d)) := by rw [hd1]; ring
    _ = d * (x i₀ + S₁ / d) ^ 2 + (Q - S₁ * (S₁ / d)) := by ring

private lemma dotProduct_map_mulVec_neg_of_isNegDefOn
    {𝕜 L : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Field L] [LinearOrder L] [IsStrictOrderedRing L] {f : 𝕜 →+* L} (hf : StrictMono f) :
    ∀ (n : ℕ) {τ : Type*} [Fintype τ], Fintype.card τ = n →
      ∀ {M : Matrix τ τ 𝕜}, M.IsNegDefOn Set.univ →
      ∀ {v : τ → L}, v ≠ 0 → v ⬝ᵥ ((M.map f) *ᵥ v) < 0 := by
  intro n
  induction n with
  | zero =>
    intro τ _ hcard M _ v hv
    have : IsEmpty τ := Fintype.card_eq_zero_iff.mp hcard
    exact (hv (Subsingleton.elim v 0)).elim
  | succ k ih =>
    intro τ _ hcard M hM v hv
    classical
    obtain ⟨i₀⟩ : Nonempty τ := Fintype.card_pos_iff.mp (hcard ▸ Nat.succ_pos k)
    have hd_neg : M i₀ i₀ < 0 := hM.diag_neg (Set.mem_univ i₀)
    have hfd_neg : f (M i₀ i₀) < 0 := by simpa only [map_zero] using hf hd_neg
    have hfd_ne : (M.map f) i₀ i₀ ≠ 0 := by simpa only [map_apply] using hfd_neg.ne
    have hSymm : ∀ i j : τ, M i j = M j i := fun i j ↦ hM.symmOn (Set.mem_univ i) (Set.mem_univ j)
    have hSymmL : ∀ i j : τ, (M.map f) i j = (M.map f) j i := fun i j ↦ by
      simp only [map_apply, hSymm i j]
    let τ' := { j : τ // j ≠ i₀ }
    let M' : Matrix τ' τ' 𝕜 :=
      Matrix.of fun j l ↦ M j.val l.val - M j.val i₀ * M i₀ l.val / M i₀ i₀
    have hcard' : Fintype.card τ' = k := by
      have hc := sum_subtype_ne_add i₀ (fun _ : τ ↦ (1 : ℕ))
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hcard] at hc
      dsimp only [τ']; omega
    have hM' : M'.IsNegDefOn Set.univ := by
      refine ⟨fun j _ l _ ↦ ?_, fun y _ hy ↦ ?_⟩
      · simp only [M', of_apply, hSymm j.val l.val, hSymm j.val i₀, hSymm i₀ l.val]; ring
      · let w : τ' → 𝕜 := fun j ↦ y j
        have hw : w ≠ 0 := fun h0 ↦ hy (by ext j; exact congrFun h0 j)
        let x : τ → 𝕜 := fun i ↦
          if h : i = i₀ then -∑ j : τ', (M i₀ j.val / M i₀ i₀) * w j else w ⟨i, h⟩
        have hx_i0 : x i₀ = -∑ j : τ', (M i₀ j.val / M i₀ i₀) * w j := by simp [x]
        have hx_sub : ∀ j : τ', x j.val = w j := fun j ↦ by simp [x, j.2]
        have hx_ne : Finsupp.equivFunOnFinite.symm x ≠ 0 := by
          obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
          exact fun h0 ↦ hj (hx_sub j ▸ congrFun (congrArg Finsupp.equivFunOnFinite h0) j.val)
        have hlt := hM.finsuppBilin_self_neg (Set.subset_univ _) hx_ne
        have hsum_eq : (∑ j : τ', (M i₀ j.val / M i₀ i₀) * x j.val) =
            ∑ j : τ', (M i₀ j.val / M i₀ i₀) * w j :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hx_sub j]
        rw [finsuppBilin_equivFunOnFinite_symm_eq_dotProduct_mulVec,
          schur_quad_decomp M hSymm i₀ hd_neg.ne x, hx_i0, hsum_eq, neg_add_cancel,
          zero_pow two_ne_zero, mul_zero, zero_add, funext hx_sub] at hlt
        have hy_eq : y = Finsupp.equivFunOnFinite.symm w := by ext j; rfl
        rwa [hy_eq, finsuppBilin_equivFunOnFinite_symm_eq_dotProduct_mulVec]
    have hmapM' : (Matrix.of fun j l : τ' ↦
        (M.map f) j.val l.val - (M.map f) j.val i₀ * (M.map f) i₀ l.val / (M.map f) i₀ i₀) =
        M'.map f := by ext j l; simp [M']
    rw [schur_quad_decomp (M.map f) hSymmL i₀ hfd_ne v, hmapM']
    let v' : τ' → L := fun j ↦ v j.val
    have hsq_nonpos : (M.map f) i₀ i₀ *
        (v i₀ + ∑ j : τ', ((M.map f) i₀ j.val / (M.map f) i₀ i₀) * v j.val) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hfd_neg.le (sq_nonneg _)
    by_cases hv' : v' = 0
    · have hsum0 : (∑ j : τ', ((M.map f) i₀ j.val / (M.map f) i₀ i₀) * v j.val) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by rw [show v j.val = 0 from congrFun hv' j, mul_zero]
      have hvi0 : v i₀ ≠ 0 := fun h0 ↦ hv (funext fun i ↦
        if hi : i = i₀ then hi ▸ h0 else congrFun hv' ⟨i, hi⟩)
      have hv'0 : v' ⬝ᵥ ((M'.map f) *ᵥ v') = 0 := by rw [hv', zero_dotProduct]
      change _ + v' ⬝ᵥ ((M'.map f) *ᵥ v') < 0
      rw [hsum0, add_zero, hv'0, add_zero, map_apply]
      exact mul_neg_of_neg_of_pos hfd_neg (sq_pos_of_ne_zero hvi0)
    · linarith [ih hcard' hM' hv']

private lemma map_finsuppBilin_single {ι R S' : Type*} [CommRing R] [CommRing S']
    {f : R →+* S'} (A : Matrix ι ι R) (P : ι →₀ R) (i : ι) :
    (A.map f).finsuppBilin (P.mapRange f f.map_zero) (Finsupp.single i 1) =
      f (A.finsuppBilin P (Finsupp.single i 1)) := by
  have h1 : (Finsupp.single i (1 : S')) = (Finsupp.single i (1 : R)).mapRange f f.map_zero := by
    rw [Finsupp.mapRange_single, f.map_one]
  rw [h1, map_finsuppBilin]

/-- Scalar-extension invariance of `Matrix.IsBilinNefOn` along a strictly monotone ring homomorphism
between ordered commutative rings. -/
theorem isBilinNefOn_mapRange_iff {ι R S' : Type*} [CommRing R] [LinearOrder R]
    [CommRing S'] [LinearOrder S'] {f : R →+* S'} (hf : StrictMono f)
    {A : Matrix ι ι R} {S : Set ι} {P : ι →₀ R} :
    (A.map f).IsBilinNefOn S (P.mapRange f f.map_zero) ↔ A.IsBilinNefOn S P := by
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · have hge := h hi
    rw [map_finsuppBilin_single, ← f.map_zero] at hge
    exact hf.le_iff_le.mp hge
  · rw [map_finsuppBilin_single, ← f.map_zero]
    exact hf.monotone (h hi)

/-- Scalar-extension invariance of `Matrix.IsBilinNef` along a strictly monotone ring homomorphism
between ordered commutative rings. -/
theorem isBilinNef_mapRange_iff {ι R S' : Type*} [CommRing R] [LinearOrder R]
    [CommRing S'] [LinearOrder S'] {f : R →+* S'} (hf : StrictMono f)
    {A : Matrix ι ι R} {P : ι →₀ R} :
    (A.map f).IsBilinNef (P.mapRange f f.map_zero) ↔ A.IsBilinNef P :=
  isBilinNefOn_mapRange_iff hf

variable {ι 𝕜 L : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

/-- **Scalar-extension invariance of relative negative definiteness**: along any strictly monotone
ring homomorphism `f : 𝕜 →+* L` between linearly ordered fields, `(A.map f).IsNegDefOn S` holds if
and only if `A.IsNegDefOn S` holds. -/
theorem isNegDefOn_map_iff {f : 𝕜 →+* L} (hf : StrictMono f)
    {A : Matrix ι ι 𝕜} {S : Set ι} :
    (A.map f).IsNegDefOn S ↔ A.IsNegDefOn S := by
  refine ⟨fun h ↦ ⟨fun i hi j hj ↦ hf.injective (h.symmOn hi hj), fun x hxS hx ↦ ?_⟩,
    fun h ↦ ⟨fun i hi j hj ↦ by simp only [map_apply, h.symmOn hi hj], fun x hxS hx ↦ ?_⟩⟩
  · let xL : ι →₀ L := x.mapRange f f.map_zero
    have hsupp : xL.support = x.support :=
      Finsupp.support_mapRange_of_injective f.map_zero x hf.injective
    have hxL_ne : xL ≠ 0 := fun h0 ↦ hx (by
      rw [← Finsupp.support_eq_empty, ← hsupp, h0, Finsupp.support_zero])
    have hlt := h.finsuppBilin_self_neg (hsupp ▸ hxS) hxL_ne
    rw [map_finsuppBilin, ← f.map_zero] at hlt
    exact hf.lt_iff_lt.mp hlt
  · classical
    let T : Finset ι := x.support
    let AT : Matrix ↥T ↥T 𝕜 := A.submatrix Subtype.val Subtype.val
    have hNegAT : AT.IsNegDefOn Set.univ := (h.mono hxS).submatrix_subtype
    let v : ↥T → L := fun t ↦ x t.val
    obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hx
    have hv_ne : v ≠ 0 := fun h0 ↦ Finsupp.mem_support_iff.mp hi₀ (congrFun h0 ⟨i₀, hi₀⟩)
    let emb : ↥T ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
    have hx_emb : x = (Finsupp.equivFunOnFinite.symm v).embDomain emb := by
      ext k
      by_cases hk : k ∈ T
      · have hval : k = emb ⟨k, hk⟩ := rfl
        rw [hval, Finsupp.embDomain_apply_self]
        rfl
      · rw [Finsupp.notMem_support_iff.mp hk, Finsupp.embDomain_of_notMem_range]
        rintro ⟨t, rfl⟩; exact hk t.2
    have hmap_sub : (A.map f).submatrix (Subtype.val : ↥T → ι) Subtype.val = AT.map f := by
      ext t s; rfl
    have hbilin : (A.map f).finsuppBilin x x = v ⬝ᵥ ((AT.map f) *ᵥ v) := by
      conv_lhs => rw [hx_emb]
      rw [← finsuppBilin_equivFunOnFinite_symm_eq_dotProduct_mulVec, ← hmap_sub,
        finsuppBilin_apply, finsuppBilin_apply, Finsupp.sum_embDomain]
      exact Finsupp.sum_congr fun _ _ ↦ by rw [Finsupp.sum_embDomain]; rfl
    rw [hbilin]
    exact dotProduct_map_mulVec_neg_of_isNegDefOn hf (Fintype.card ↥T) rfl hNegAT hv_ne

/-- Scalar-extension invariance of `Matrix.IsZariskiDecomp` along a strictly monotone embedding
`f : 𝕜 →+* L` between linearly ordered fields. -/
theorem isZariskiDecomp_mapRange_iff {f : 𝕜 →+* L} (hf : StrictMono f)
    {A : Matrix ι ι 𝕜} {D P N : ι →₀ 𝕜} :
    (A.map f).IsZariskiDecomp (D.mapRange f f.map_zero)
      (P.mapRange f f.map_zero) (N.mapRange f f.map_zero) ↔
      A.IsZariskiDecomp D P N := by
  have hsupp : (N.mapRange f f.map_zero).support = N.support :=
    Finsupp.support_mapRange_of_injective f.map_zero N hf.injective
  refine ⟨fun h ↦ ⟨?_, (isBilinNef_mapRange_iff hf).mp h.isBilinNef, fun k ↦ ?_,
      (isNegDefOn_map_iff hf).mp (hsupp ▸ h.isNegDefOn), fun i hi ↦ ?_⟩,
    fun h ↦ ⟨?_, (isBilinNef_mapRange_iff hf).mpr h.isBilinNef, fun k ↦ ?_,
      hsupp.symm ▸ (isNegDefOn_map_iff hf).mpr h.isNegDefOn, fun i hi ↦ ?_⟩⟩
  · ext k
    have hk := DFunLike.congr_fun h.eq_add k
    simp only [Finsupp.mapRange_apply, Finsupp.coe_add, Pi.add_apply, ← map_add] at hk ⊢
    exact hf.injective hk
  · have hk : 0 ≤ f (N k) := by
      simpa only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.mapRange_apply] using h.nonneg k
    rw [← f.map_zero] at hk; exact hf.le_iff_le.mp hk
  · have h0 := h.finsuppBilin_single_eq_zero (hsupp.symm ▸ hi)
    rw [map_finsuppBilin_single, ← f.map_zero] at h0; exact hf.injective h0
  · ext k; simp only [Finsupp.mapRange_apply, Finsupp.coe_add, Pi.add_apply, ← map_add, h.eq_add]
  · change 0 ≤ f (N k); rw [← f.map_zero]; exact hf.monotone (h.nonneg k)
  · rw [map_finsuppBilin_single, h.finsuppBilin_single_eq_zero (hsupp ▸ hi), f.map_zero]

/-- **Descent and ascent of Zariski decompositions along ordered field extensions**: for any
strictly monotone field homomorphism `f : 𝕜 →+* L`, `D.mapRange f f.map_zero` admits a Zariski
decomposition `(PL, NL)` over `L` with respect to `A.map f` if and only if `D` admits a Zariski
decomposition `(PK, NK)` over `𝕜` with respect to `A`. -/
theorem exists_isZariskiDecomp_mapRange_iff {f : 𝕜 →+* L} (hf : StrictMono f)
    (A : Matrix ι ι 𝕜) (D : ι →₀ 𝕜) :
    (∃ PL NL : ι →₀ L,
        (A.map f).IsZariskiDecomp (D.mapRange f f.map_zero) PL NL) ↔
      ∃ PK NK : ι →₀ 𝕜, A.IsZariskiDecomp D PK NK := by
  refine ⟨fun ⟨PL, NL, hZL⟩ ↦ ?_, fun ⟨PK, NK, hZK⟩ ↦
    ⟨PK.mapRange f f.map_zero, NK.mapRange f f.map_zero,
      (isZariskiDecomp_mapRange_iff hf).mpr hZK⟩⟩
  let DL : ι →₀ L := D.mapRange f f.map_zero
  let T : Finset ι := NL.support
  have hNegK : A.IsNegDefOn (T : Set ι) := (isNegDefOn_map_iff hf).mp hZL.isNegDefOn
  obtain ⟨NK, ⟨hNK_supp, hNK_eq⟩, -⟩ :=
    (hNegK.existsUnique_supported_finsuppBilin_eq Set.Subset.rfl
      (fun t ↦ A.finsuppBilin D (Finsupp.single t 1))).1
  let NKL : ι →₀ L := NK.mapRange f f.map_zero
  have hNKL_supp : (NKL.support : Set ι) ⊆ (T : Set ι) := by
    rw [Finsupp.support_mapRange_of_injective f.map_zero NK hf.injective]; exact hNK_supp
  have hNKL_eq : ∀ t ∈ T,
      (A.map f).finsuppBilin NKL (Finsupp.single t 1) =
        (A.map f).finsuppBilin DL (Finsupp.single t 1) := fun t ht ↦ by
    rw [map_finsuppBilin_single, hNK_eq t ht, ← map_finsuppBilin_single]
  have hNL_eq : ∀ t ∈ T,
      (A.map f).finsuppBilin NL (Finsupp.single t 1) =
        (A.map f).finsuppBilin DL (Finsupp.single t 1) := fun t ht ↦ by
    change (A.map f).finsuppBilin NL (Finsupp.single t 1) =
      (A.map f).finsuppBilin (D.mapRange f f.map_zero) (Finsupp.single t 1)
    rw [hZL.eq_add, map_add, LinearMap.add_apply, hZL.finsuppBilin_single_eq_zero ht, zero_add]
  obtain ⟨_, _, huniqL⟩ :=
    (hZL.isNegDefOn.existsUnique_supported_finsuppBilin_eq Set.Subset.rfl
      (fun t ↦ (A.map f).finsuppBilin DL (Finsupp.single t 1))).1
  have hNKL_NL : NK.mapRange f f.map_zero = NL :=
    (huniqL NKL ⟨hNKL_supp, hNKL_eq⟩).trans (huniqL NL ⟨Set.Subset.rfl, hNL_eq⟩).symm
  let PK : ι →₀ 𝕜 := D - NK
  have hPKL_PL : PK.mapRange f f.map_zero = PL := by
    ext k
    have hk : DL k = PL k + NL k := DFunLike.congr_fun hZL.eq_add k
    have hnk : (NK.mapRange f f.map_zero) k = NL k := DFunLike.congr_fun hNKL_NL k
    simp only [PK, DL, Finsupp.mapRange_apply, Finsupp.coe_sub, Pi.sub_apply,
      map_sub] at hk hnk ⊢
    linarith
  refine ⟨PK, NK, (isZariskiDecomp_mapRange_iff hf).mp ?_⟩
  rwa [hPKL_PL, hNKL_NL]

/-- Under `A.IsOffDiagNonneg`, any Zariski decomposition `(PL, NL)` of `D.mapRange f f.map_zero`
over `L` coincides with the scalar extension of any Zariski decomposition `(PK, NK)` of `D` over
`𝕜`. -/
theorem eq_mapRange_of_isZariskiDecomp {f : 𝕜 →+* L} (hf : StrictMono f)
    {A : Matrix ι ι 𝕜} (hOff : A.IsOffDiagNonneg) {D PK NK : ι →₀ 𝕜} {PL NL : ι →₀ L}
    (hZL : (A.map f).IsZariskiDecomp (D.mapRange f f.map_zero) PL NL)
    (hZK : A.IsZariskiDecomp D PK NK) :
    PL = PK.mapRange f f.map_zero ∧ NL = NK.mapRange f f.map_zero :=
  hZL.unique ((isZariskiDecomp_mapRange_iff hf).mpr hZK) (hOff.map hf.monotone)

end ScalarExtension

end Matrix

namespace AlgebraicGeometry

section AutomaticRationality
open TauCeti.AlgebraicGeometry
variable {ι : Type*}

private lemma algebraMap_rat_real_eq_cast (q : ℚ) : (algebraMap ℚ ℝ) q = (q : ℝ) := rfl

private lemma strictMono_algebraMap_rat_real : StrictMono (algebraMap ℚ ℝ) := fun a b hab ↦ by
  rw [algebraMap_rat_real_eq_cast, algebraMap_rat_real_eq_cast]
  exact Rat.cast_strictMono hab

private lemma toRealWeilDivisor_eq_mapRange (D : RatWeilDivisor ι) :
    D.toRealWeilDivisor = D.mapRange (algebraMap ℚ ℝ) (map_zero _) := by
  ext x
  rw [RatWeilDivisor.toRealWeilDivisor_apply, Finsupp.mapRange_apply, algebraMap_rat_real_eq_cast]

/-- Scalar-extension invariance of Zariski decompositions from `RatWeilDivisor ι` to
`RealWeilDivisor ι`. -/
theorem isZariskiDecomp_toRealWeilDivisor_iff {A : Matrix ι ι ℚ} {D P N : RatWeilDivisor ι} :
    (A.map (algebraMap ℚ ℝ)).IsZariskiDecomp D.toRealWeilDivisor
      P.toRealWeilDivisor N.toRealWeilDivisor ↔
      A.IsZariskiDecomp D P N := by
  rw [toRealWeilDivisor_eq_mapRange D, toRealWeilDivisor_eq_mapRange P,
    toRealWeilDivisor_eq_mapRange N]
  exact Matrix.isZariskiDecomp_mapRange_iff strictMono_algebraMap_rat_real

/-- **Automatic `ℚ`-rationality of Zariski decompositions**: for any rational matrix
`A : Matrix ι ι ℚ` and rational divisor `D : RatWeilDivisor ι`, the real scalar extension
`D.toRealWeilDivisor` admits a real Zariski decomposition with respect to `A.map (algebraMap ℚ ℝ)`
if and only if `D` admits a rational Zariski decomposition `(PQ, NQ)` in `RatWeilDivisor ι` with
respect to `A`. -/
theorem exists_isZariskiDecomp_toReal_iff (A : Matrix ι ι ℚ) (D : RatWeilDivisor ι) :
    (∃ PR NR : RealWeilDivisor ι,
        (A.map (algebraMap ℚ ℝ)).IsZariskiDecomp D.toRealWeilDivisor PR NR) ↔
      ∃ PQ NQ : RatWeilDivisor ι, A.IsZariskiDecomp D PQ NQ := by
  rw [toRealWeilDivisor_eq_mapRange D]
  exact Matrix.exists_isZariskiDecomp_mapRange_iff strictMono_algebraMap_rat_real A D

/-- When `A : Matrix ι ι ℚ` is off-diagonally nonnegative, the unique real Zariski decomposition
`(PR, NR)` of `D.toRealWeilDivisor` coincides with `(PQ.toRealWeilDivisor, NQ.toRealWeilDivisor)`
for the rational Zariski decomposition `(PQ, NQ)` of `D`. -/
theorem eq_toRealWeilDivisor_of_isZariskiDecomp {A : Matrix ι ι ℚ} (hOff : A.IsOffDiagNonneg)
    {D PQ NQ : RatWeilDivisor ι} {PR NR : RealWeilDivisor ι}
    (hZR : (A.map (algebraMap ℚ ℝ)).IsZariskiDecomp D.toRealWeilDivisor PR NR)
    (hZQ : A.IsZariskiDecomp D PQ NQ) :
    PR = PQ.toRealWeilDivisor ∧ NR = NQ.toRealWeilDivisor :=
  hZR.unique (isZariskiDecomp_toRealWeilDivisor_iff.mpr hZQ)
    (hOff.map strictMono_algebraMap_rat_real.monotone)

end AutomaticRationality

end AlgebraicGeometry

/-! ### Part 5: Blowup Separation and `[Nontrivial]` Witnesses on `Fin 2` -/

namespace Matrix

section BlowupWitnesses

/-- The pseudoeffective non-nef divisor $D = 2 H + E = 2 e_0 + e_1$ on the blown-up projective plane
lattice `Fin 2 →₀ R`. -/
noncomputable def blowupZariskiDivisor (R : Type*) [Ring R] : Fin 2 →₀ R :=
  2 • Finsupp.single 0 1 + Finsupp.single 1 1

/-- Definitional formula for `Matrix.blowupZariskiDivisor`. -/
theorem blowupZariskiDivisor_def (R : Type*) [Ring R] :
    blowupZariskiDivisor R = 2 • Finsupp.single 0 1 + Finsupp.single 1 1 := rfl

/-- Coefficient of `Matrix.blowupZariskiDivisor R` at index `0`. -/
@[simp, grind =] theorem blowupZariskiDivisor_zero (R : Type*) [Ring R] :
    blowupZariskiDivisor R 0 = 2 := by
  simp only [blowupZariskiDivisor_def, two_smul, Finsupp.coe_add, Pi.add_apply,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne Fin.zero_ne_one, add_zero]
  norm_num

/-- Coefficient of `Matrix.blowupZariskiDivisor R` at index `1`. -/
@[simp, grind =] theorem blowupZariskiDivisor_one (R : Type*) [Ring R] :
    blowupZariskiDivisor R 1 = 1 := by simp [blowupZariskiDivisor_def]

/-- The non-pseudoeffective divisor $D' = -H + E = -e_0 + e_1$ on the blown-up projective plane
lattice `Fin 2 →₀ R`, which admits no Zariski decomposition. -/
noncomputable def blowupNoZariskiDivisor (R : Type*) [Ring R] : Fin 2 →₀ R :=
  -Finsupp.single 0 1 + Finsupp.single 1 1

/-- Definitional formula for `Matrix.blowupNoZariskiDivisor`. -/
theorem blowupNoZariskiDivisor_def (R : Type*) [Ring R] :
    blowupNoZariskiDivisor R = -Finsupp.single 0 1 + Finsupp.single 1 1 := rfl

/-- Coefficient of `Matrix.blowupNoZariskiDivisor R` at index `0`. -/
@[simp, grind =] theorem blowupNoZariskiDivisor_zero (R : Type*) [Ring R] :
    blowupNoZariskiDivisor R 0 = -1 := by simp [blowupNoZariskiDivisor_def]

/-- Coefficient of `Matrix.blowupNoZariskiDivisor R` at index `1`. -/
@[simp, grind =] theorem blowupNoZariskiDivisor_one (R : Type*) [Ring R] :
    blowupNoZariskiDivisor R 1 = 1 := by simp [blowupNoZariskiDivisor_def]

/-- On `Fin 2` with `Matrix.blowupHyperbolicMatrix R`, the divisor `D = 2 H + E` has Zariski
decomposition `(P, N) = (2 H, E)` with self-intersections `⟨D, D⟩ = 3 < 4 = ⟨P, P⟩`. -/
theorem isZariskiDecomp_blowupHyperbolic (R : Type*) [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    let P : Fin 2 →₀ R := 2 • Finsupp.single 0 1
    let N : Fin 2 →₀ R := Finsupp.single 1 1
    (blowupHyperbolicMatrix R).IsZariskiDecomp (blowupZariskiDivisor R) P N ∧
      (blowupHyperbolicMatrix R).finsuppBilin (blowupZariskiDivisor R)
        (blowupZariskiDivisor R) = 3 ∧
      (blowupHyperbolicMatrix R).finsuppBilin P P = 4 ∧
      (blowupHyperbolicMatrix R).finsuppBilin (blowupZariskiDivisor R)
        (blowupZariskiDivisor R) < (blowupHyperbolicMatrix R).finsuppBilin P P := by
  dsimp only
  let P : Fin 2 →₀ R := 2 • Finsupp.single 0 1
  let N : Fin 2 →₀ R := Finsupp.single 1 1
  have hsupp : (N.support : Set (Fin 2)) = {(1 : Fin 2)} := by ext k; simp [N]
  have hP_nef : (blowupHyperbolicMatrix R).IsBilinNef P := isBilinNef_iff.mpr fun i ↦ by
    simp only [P, two_smul, map_add, LinearMap.add_apply, finsuppBilin_single_single, one_mul,
      mul_one]
    fin_cases i
    · change (0 : R) ≤ blowupHyperbolicMatrix R 0 0 + blowupHyperbolicMatrix R 0 0
      rw [blowupHyperbolicMatrix_zero_zero]; exact add_nonneg zero_le_one zero_le_one
    · change (0 : R) ≤ blowupHyperbolicMatrix R 0 1 + blowupHyperbolicMatrix R 0 1
      rw [blowupHyperbolicMatrix_zero_one, add_zero]
  have hZ : (blowupHyperbolicMatrix R).IsZariskiDecomp (blowupZariskiDivisor R) P N := by
    refine ⟨blowupZariskiDivisor_def R, hP_nef, Finsupp.single_nonneg.mpr zero_le_one,
      hsupp ▸ isNegDefOn_singleton_one_blowupHyperbolicMatrix R, fun i hi ↦ ?_⟩
    have hi_set : i ∈ (N.support : Set (Fin 2)) := hi
    rw [hsupp, Set.mem_singleton_iff] at hi_set
    subst hi_set
    simp only [P, two_smul, map_add, LinearMap.add_apply, finsuppBilin_single_single,
      blowupHyperbolicMatrix_zero_one, mul_zero, zero_mul, add_zero]
  have hPP : (blowupHyperbolicMatrix R).finsuppBilin P P = 4 := by
    simp only [P, two_smul, map_add, LinearMap.add_apply, finsuppBilin_single_single,
      blowupHyperbolicMatrix_zero_zero, mul_one]
    norm_num
  have hNN : (blowupHyperbolicMatrix R).finsuppBilin N N = -1 := by
    simp only [N, finsuppBilin_single_single, blowupHyperbolicMatrix_one_one, one_mul, mul_one]
  have hDD : (blowupHyperbolicMatrix R).finsuppBilin (blowupZariskiDivisor R)
      (blowupZariskiDivisor R) = 3 := by
    rw [hZ.finsuppBilin_self_eq (isSymm_blowupHyperbolicMatrix R), hPP, hNN]; norm_num
  exact ⟨hZ, hDD, hPP, by rw [hDD, hPP]; norm_num⟩

/-- Uniqueness of the Zariski decomposition `(2 H, E)` of `blowupZariskiDivisor R` with respect to
`Matrix.blowupHyperbolicMatrix R`. -/
theorem unique_isZariskiDecomp_blowupHyperbolic (R : Type*) [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    ∃! p : (Fin 2 →₀ R) × (Fin 2 →₀ R),
      (blowupHyperbolicMatrix R).IsZariskiDecomp (blowupZariskiDivisor R) p.1 p.2 := by
  have hZ := (isZariskiDecomp_blowupHyperbolic R).1
  refine ⟨(2 • Finsupp.single 0 1, Finsupp.single 1 1), hZ, fun p hp ↦ ?_⟩
  obtain ⟨hP, hN⟩ := hp.unique hZ (isOffDiagNonneg_blowupHyperbolicMatrix R)
  exact Prod.ext hP hN

/-- On `Fin 2` with `Matrix.blowupHyperbolicMatrix R`, the divisor `D' = -H + E` admits no Zariski
decomposition `(P, N)`. -/
theorem not_exists_isZariskiDecomp_blowupHyperbolic (R : Type*) [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    ¬ ∃ P N : Fin 2 →₀ R,
      (blowupHyperbolicMatrix R).IsZariskiDecomp (blowupNoZariskiDivisor R) P N := by
  rintro ⟨P, N, hZ⟩
  have hpair : (blowupHyperbolicMatrix R).finsuppBilin P (Finsupp.single 0 1) = P 0 := by
    rw [finsuppBilin_single_right, Finsupp.sum_fintype _ _ (by intro; simp), Fin.sum_univ_two,
      blowupHyperbolicMatrix_zero_zero, blowupHyperbolicMatrix_one_zero, mul_one, mul_zero,
      add_zero]
  have hP0_nonneg : 0 ≤ P 0 := hpair ▸ hZ.isBilinNef.apply 0
  have hN0_nonneg : 0 ≤ N 0 := hZ.nonneg 0
  have hD0 : blowupNoZariskiDivisor R 0 = P 0 + N 0 := DFunLike.congr_fun hZ.eq_add 0
  rw [blowupNoZariskiDivisor_zero] at hD0
  have h1 : (0 : R) < 1 := zero_lt_one
  linarith

/-- Nontrivial positive and negative witnesses for `Matrix.IsBilinNef` on `Fin 2 →₀ ℚ`:
`2 • Finsupp.single 0 1` is nef whereas `blowupZariskiDivisor ℚ` is not. -/
theorem exists_isBilinNef_and_not_isBilinNef_rat :
    (∃ P : Fin 2 →₀ ℚ, P ≠ 0 ∧ (blowupHyperbolicMatrix ℚ).IsBilinNef P) ∧
      (∃ Q : Fin 2 →₀ ℚ, ¬ (blowupHyperbolicMatrix ℚ).IsBilinNef Q) := by
  have hZ := (isZariskiDecomp_blowupHyperbolic ℚ).1
  refine ⟨⟨2 • Finsupp.single 0 1, fun h0 ↦ ?_, hZ.isBilinNef⟩, ⟨blowupZariskiDivisor ℚ, ?_⟩⟩
  · have h00 := DFunLike.congr_fun h0 0; norm_num [two_smul] at h00
  · rw [hZ.isBilinNef_iff_eq_zero (isOffDiagNonneg_blowupHyperbolicMatrix ℚ)]
    exact Finsupp.single_ne_zero.mpr one_ne_zero

/-- Nontrivial positive and negative witnesses for `Matrix.IsBilinNef` on `Fin 2 →₀ ℝ`:
`2 • Finsupp.single 0 1` is nef whereas `blowupZariskiDivisor ℝ` is not. -/
theorem exists_isBilinNef_and_not_isBilinNef_real :
    (∃ P : Fin 2 →₀ ℝ, P ≠ 0 ∧ (blowupHyperbolicMatrix ℝ).IsBilinNef P) ∧
      (∃ Q : Fin 2 →₀ ℝ, ¬ (blowupHyperbolicMatrix ℝ).IsBilinNef Q) := by
  have hZ := (isZariskiDecomp_blowupHyperbolic ℝ).1
  refine ⟨⟨2 • Finsupp.single 0 1, fun h0 ↦ ?_, hZ.isBilinNef⟩, ⟨blowupZariskiDivisor ℝ, ?_⟩⟩
  · have h00 := DFunLike.congr_fun h0 0; norm_num [two_smul] at h00
  · rw [hZ.isBilinNef_iff_eq_zero (isOffDiagNonneg_blowupHyperbolicMatrix ℝ)]
    exact Finsupp.single_ne_zero.mpr one_ne_zero

/-- Nontrivial positive and negative witnesses for `Matrix.IsZariskiDecomp` over `ℚ`:
`blowupZariskiDivisor ℚ` admits a Zariski decomposition with nonzero negative part, while
`blowupNoZariskiDivisor ℚ` admits none. -/
theorem exists_isZariskiDecomp_and_not_exists_rat :
    (∃ D P N : Fin 2 →₀ ℚ, N ≠ 0 ∧ (blowupHyperbolicMatrix ℚ).IsZariskiDecomp D P N) ∧
      (∃ D' : Fin 2 →₀ ℚ, ¬ ∃ P N : Fin 2 →₀ ℚ,
        (blowupHyperbolicMatrix ℚ).IsZariskiDecomp D' P N) :=
  ⟨⟨blowupZariskiDivisor ℚ, 2 • Finsupp.single 0 1, Finsupp.single 1 1,
      Finsupp.single_ne_zero.mpr one_ne_zero, (isZariskiDecomp_blowupHyperbolic ℚ).1⟩,
    ⟨blowupNoZariskiDivisor ℚ, not_exists_isZariskiDecomp_blowupHyperbolic ℚ⟩⟩

/-- Nontrivial positive and negative witnesses for `Matrix.IsZariskiDecomp` over `ℝ`:
`blowupZariskiDivisor ℝ` admits a Zariski decomposition with nonzero negative part, while
`blowupNoZariskiDivisor ℝ` admits none. -/
theorem exists_isZariskiDecomp_and_not_exists_real :
    (∃ D P N : Fin 2 →₀ ℝ, N ≠ 0 ∧ (blowupHyperbolicMatrix ℝ).IsZariskiDecomp D P N) ∧
      (∃ D' : Fin 2 →₀ ℝ, ¬ ∃ P N : Fin 2 →₀ ℝ,
        (blowupHyperbolicMatrix ℝ).IsZariskiDecomp D' P N) :=
  ⟨⟨blowupZariskiDivisor ℝ, 2 • Finsupp.single 0 1, Finsupp.single 1 1,
      Finsupp.single_ne_zero.mpr one_ne_zero, (isZariskiDecomp_blowupHyperbolic ℝ).1⟩,
    ⟨blowupNoZariskiDivisor ℝ, not_exists_isZariskiDecomp_blowupHyperbolic ℝ⟩⟩

/-- Nontrivial positive and negative witnesses for `Matrix.IsRelZariskiDecomp` on `{(1 : Fin 2)}`
over `ℚ`: `blowupZariskiDivisor ℚ` has a relative Zariski decomposition on `{1}`, whereas
`(blowupZariskiDivisor ℚ, 0)` is not a relative Zariski decomposition on `{1}`. -/
theorem exists_isRelZariskiDecomp_and_not_rat :
    (∃ D P N : Fin 2 →₀ ℚ, N ≠ 0 ∧
        (blowupHyperbolicMatrix ℚ).IsRelZariskiDecomp {(1 : Fin 2)} D P N) ∧
      (∃ D : Fin 2 →₀ ℚ,
        ¬ (blowupHyperbolicMatrix ℚ).IsRelZariskiDecomp {(1 : Fin 2)} D D 0) := by
  have hZ := (isZariskiDecomp_blowupHyperbolic ℚ).1
  have hsupp : ((Finsupp.single (1 : Fin 2) (1 : ℚ)).support : Set (Fin 2)) ⊆ {(1 : Fin 2)} :=
    mod_cast Finsupp.support_single_subset
  refine ⟨⟨blowupZariskiDivisor ℚ, 2 • Finsupp.single 0 1, Finsupp.single 1 1,
      Finsupp.single_ne_zero.mpr one_ne_zero,
      hZ.isRelZariskiDecomp_univ.mono (Set.subset_univ _) hsupp⟩,
    ⟨blowupZariskiDivisor ℚ, ?_⟩⟩
  rw [isRelZariskiDecomp_zero_right_iff]
  intro hnef
  have h1 := hnef.apply (Set.mem_singleton (1 : Fin 2))
  rw [blowupZariskiDivisor_def, two_smul, map_add, map_add, LinearMap.add_apply,
    LinearMap.add_apply, finsuppBilin_single_single, finsuppBilin_single_single,
    blowupHyperbolicMatrix_zero_one, blowupHyperbolicMatrix_one_one] at h1
  norm_num at h1

end BlowupWitnesses

end Matrix
