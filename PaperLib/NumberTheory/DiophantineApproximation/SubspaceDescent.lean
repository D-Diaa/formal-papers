module

public import PaperLib.NumberTheory.DiophantineApproximation.GaloisDescent
public import PaperLib.NumberTheory.DiophantineApproximation.ProjHilbertVeronese.Basic
public import PaperLib.NumberTheory.DiophantineApproximation.ProjHilbertVeronese.Hilbert
public import PaperLib.NumberTheory.DiophantineApproximation.ProjHilbertVeronese.Veronese
public import PaperLib.NumberTheory.DiophantineApproximation.SubspaceConsequences.Gaussian
public import PaperLib.NumberTheory.DiophantineApproximation.SubspaceConsequences.GeneralPosition
public import PaperLib.NumberTheory.DiophantineApproximation.SubspaceConsequences.Hyperplane
public import PaperLib.NumberTheory.DiophantineApproximation.SubspaceConsequences.Ridout
public import PaperLib.NumberTheory.DiophantineApproximation.SubspaceCovering

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.NumberTheory.Height.Twisted.Determinant

/-!
# Galois Lift and Hyperplane Descent for the Quantitative Subspace Theorem

Proves `NumberField.evertseSchlickewei_quantitative_subspace_aux`, reducing the quantitative
Subspace Theorem over an arbitrary algebraic extension `F / K` (with bounded coefficient-ratio
degrees `≤ D`) to a finite Galois number field `G / K` in the same universe via `GaloisDescent`,
applying `NumberField.exists_hyperplanes_subspace_numberField`, and descending the resulting
hyperplane covering back to `K`.
-/

public noncomputable section

open AbsoluteValue Finset Function Module NumberField Real Set Submodule TauCeti
open TauCeti.GlobalNumberFields
open scoped BigOperators Matrix NumberField

namespace NumberField


section GaloisLiftDescent

/-- Distributivity of a real power over a finite product of nonnegative reals. -/
private theorem finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a t))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Product of `a ^ (localDeg K u / [G : ℚ])` over `u ∈ placesAbove K G v` equals
`a ^ ([K : ℚ]⁻¹)`. -/
private theorem prod_rpow_localDeg_div_finrank_rat {K G : Type*} [Field K] [NumberField K]
    [Field G] [NumberField G] [Algebra K G] {a : ℝ} (ha : 0 ≤ a) (v : Place K) :
    ∏ u ∈ placesAbove K G v, a ^ ((localDeg K u : ℝ) / (Module.finrank ℚ G : ℝ)) =
      a ^ (Module.finrank ℚ K : ℝ)⁻¹ := by
  have hfinG : (Module.finrank ℚ G : ℝ) =
      (Module.finrank ℚ K : ℝ) * (Module.finrank K G : ℝ) := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ K G).symm
  have hKpos : (0 : ℝ) < (Module.finrank ℚ K : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hKGpos : (0 : ℝ) < (Module.finrank K G : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hstep :
      ∏ u ∈ placesAbove K G v, a ^ ((localDeg K u : ℝ) / (Module.finrank ℚ G : ℝ)) =
        (∏ u ∈ placesAbove K G v, a ^ ((localDeg K u : ℝ) / (Module.finrank K G : ℝ))) ^
          (Module.finrank ℚ K : ℝ)⁻¹ := by
    rw [finset_prod_rpow _ _ (fun _ _ ↦ Real.rpow_nonneg ha _)]
    refine Finset.prod_congr rfl fun u _ ↦ ?_
    rw [← Real.rpow_mul ha, hfinG]
    congr 1
    field_simp [hKpos.ne', hKGpos.ne']
  rw [hstep, prod_rpow_localDeg_div_finrank (E := G) K ha v]

/-- Over a field `F`, the coefficient matrix of a linearly independent family of `n` linear forms
has nonzero determinant. -/
private theorem det_matrix_of_dual_ne_zero {F : Type*} [Field F] {n : ℕ}
    {L : Fin n → Module.Dual F (Fin n → F)} (hL : LinearIndependent F L) :
    (Matrix.of fun i j : Fin n ↦ L i (Pi.single j 1)).det ≠ 0 := by
  intro hdet
  set A : Matrix (Fin n) (Fin n) F := Matrix.of fun i j ↦ L i (Pi.single j 1)
  obtain ⟨c, hc_ne, hc0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr
    (by rwa [Matrix.det_transpose] : Aᵀ.det = 0)
  have hsum : ∑ i : Fin n, c i • L i = 0 := by
    refine LinearMap.ext fun x ↦ ?_
    rw [show x = ∑ j : Fin n, x j • Pi.single j (1 : F) by
      ext k; simp [Finset.sum_apply, Pi.single_apply]]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul,
      LinearMap.zero_apply]
    have hcoeff (j : Fin n) : ∑ i : Fin n, c i * L i (Pi.single j 1) = 0 := by
      have hj := congrFun hc0 j
      simpa [Matrix.mulVec, dotProduct, A, mul_comm] using hj
    simp [hcoeff]
  exact hc_ne (funext fun i ↦ Fintype.linearIndependent_iff.mp hL c hsum i)

/-- **Auxiliary Evertse–Schlickewei Quantitative Subspace Theorem**: proves the full quantitative
hyperplane covering over an arbitrary algebraic extension `F / K` with uniform constants `(t₀, B₀)`
depending only on `(n, s, D, ε)`. -/
theorem evertseSchlickewei_quantitative_subspace_aux.{w1, w2}
    {n s D : ℕ} (hn : 2 ≤ n) (hD : 1 ≤ D) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (t₀ : ℕ) (B₀ : ℝ), 1 ≤ t₀ ∧ 1 ≤ B₀ ∧
      ∀ (K : Type w1) (F : Type w2) [Field K] [NumberField K]
        [Field F] [CharZero F] [Algebra K F] [Algebra.IsAlgebraic K F]
        (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K)),
        Sinf.card + Sfin.card ≤ s →
        ∀ (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ),
        (∀ v ∈ Sinf, (w v.1).LiesOver v.1) →
        (∀ v ∈ Sfin, (w v.1).LiesOver v.1) →
        ∀ (M : ℝ), 1 ≤ M →
        ∀ (L : AbsoluteValue K ℝ → Fin n → Module.Dual F (Fin n → F)),
        (∀ v ∈ Sinf, LinearIndependent F (L v.1)) →
        (∀ v ∈ Sfin, LinearIndependent F (L v.1)) →
        (∀ v ∈ Sinf, ∀ i : Fin n, ∃ E : IntermediateField K F,
          FiniteDimensional K E ∧ Module.finrank K E ≤ D ∧
          ∀ j k : Fin n, L v.1 i (Pi.single k 1) ≠ 0 →
            L v.1 i (Pi.single j 1) / L v.1 i (Pi.single k 1) ∈ E) →
        (∀ v ∈ Sfin, ∀ i : Fin n, ∃ E : IntermediateField K F,
          FiniteDimensional K E ∧ Module.finrank K E ≤ D ∧
          ∀ j k : Fin n, L v.1 i (Pi.single k 1) ≠ 0 →
            L v.1 i (Pi.single j 1) / L v.1 i (Pi.single k 1) ∈ E) →
        (∀ v ∈ Sinf, ∀ i : Fin n, LinearMap.absMulHeight (L v.1 i) ≤ M) →
        (∀ v ∈ Sfin, ∀ i : Fin n, LinearMap.absMulHeight (L v.1 i) ≤ M) →
        ∃ ℋ : Finset (Module.Dual K (Fin n → K)),
          ℋ.card ≤ t₀ ∧ (∀ φ ∈ ℋ, φ ≠ 0) ∧
          ∀ p : Projectivization K (Fin n → K),
            B₀ * M ≤ p.absMulHeight →
            normApproxProd Sinf Sfin w L p.rep <
              ((∏ v ∈ Sinf,
                (w v.1 (Matrix.of fun i j : Fin n ↦ L v.1 i (Pi.single j 1)).det /
                  ∏ i : Fin n, LinearMap.absNorm (w v.1) (L v.1 i)) ^ v.mult) *
                ∏ v ∈ Sfin,
                  w v.1 (Matrix.of fun i j : Fin n ↦ L v.1 i (Pi.single j 1)).det /
                    ∏ i : Fin n, LinearMap.absNorm (w v.1) (L v.1 i)) *
                p.mulHeight ^ (-(n : ℝ) - ε) →
            ∃ φ ∈ ℋ, p.MemHyperplane φ := by
  classical
  let s_G : ℕ := max 1 (s * (D ^ (n * s)).factorial)
  obtain ⟨t₀, B₀, ht₀1, hB₀2, hNF_thm⟩ :=
    exists_hyperplanes_subspace_numberField.{w1} (n := n) (s_G := s_G) hn (le_max_left 1 _)
      hε0 hε1
  refine ⟨t₀, B₀, ht₀1, by linarith, ?_⟩
  intro K F _ _ _ _ _ _ Sinf Sfin hcard w hwInf hwFin M hM1 L
    hLInf hLFin hDInf hDFin hMInf hMFin
  -- Empty place set base case
  by_cases hempty : Sinf = ∅ ∧ Sfin = ∅
  · rcases hempty with ⟨rfl, rfl⟩
    refine ⟨∅, Nat.zero_le _, fun _ h ↦ (Finset.notMem_empty _ h).elim, fun p _ hlt ↦ ?_⟩
    simp only [normApproxProd_empty, Finset.prod_empty, mul_one, one_mul] at hlt
    have hle1 : p.mulHeight ^ (-(n : ℝ) - ε) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos p.one_le_mulHeight (by linarith)
    linarith
  -- Nonempty case: form compositum `E ≤ F` and Galois closure `G : Type w1`
  have hne_or : Sinf.Nonempty ∨ Sfin.Nonempty := by
    by_contra h
    push Not at h
    exact hempty h
  -- Choose ratio fields for all forms in `Sinf` and `Sfin`
  have hDInf' (p : InfinitePlace K × Fin n) :
      ∃ E : IntermediateField K F,
        p.1 ∈ Sinf → FiniteDimensional K E ∧ Module.finrank K E ≤ D ∧
          ∀ j k : Fin n, L p.1.1 p.2 (Pi.single k 1) ≠ 0 →
            L p.1.1 p.2 (Pi.single j 1) / L p.1.1 p.2 (Pi.single k 1) ∈ E := by
    by_cases hv : p.1 ∈ Sinf
    · obtain ⟨E, hE1, hE2, hE3⟩ := hDInf p.1 hv p.2
      exact ⟨E, fun _ ↦ ⟨hE1, hE2, hE3⟩⟩
    · exact ⟨⊥, fun h ↦ (hv h).elim⟩
  have hDFin' (p : FinitePlace K × Fin n) :
      ∃ E : IntermediateField K F,
        p.1 ∈ Sfin → FiniteDimensional K E ∧ Module.finrank K E ≤ D ∧
          ∀ j k : Fin n, L p.1.1 p.2 (Pi.single k 1) ≠ 0 →
            L p.1.1 p.2 (Pi.single j 1) / L p.1.1 p.2 (Pi.single k 1) ∈ E := by
    by_cases hv : p.1 ∈ Sfin
    · obtain ⟨E, hE1, hE2, hE3⟩ := hDFin p.1 hv p.2
      exact ⟨E, fun _ ↦ ⟨hE1, hE2, hE3⟩⟩
    · exact ⟨⊥, fun h ↦ (hv h).elim⟩
  choose Einf hEinf using hDInf'
  choose Efin hEfin using hDFin'
  let I : Finset ((InfinitePlace K × Fin n) ⊕ (FinitePlace K × Fin n)) :=
    (Sinf ×ˢ (Finset.univ : Finset (Fin n))).disjSum (Sfin ×ˢ (Finset.univ : Finset (Fin n)))
  let Efam : ((InfinitePlace K × Fin n) ⊕ (FinitePlace K × Fin n)) → IntermediateField K F :=
    Sum.elim Einf Efin
  have hI_card : I.card ≤ n * s := by
    simp only [I, Finset.card_disjSum, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    nlinarith
  obtain ⟨E, _hE_fin, _hE_nf, hE_rank, hE_ge⟩ := exists_finite_compositum_finrank_le I Efam D
    (fun idx hidx ↦ by
      rcases idx with p | p
      · have hp : p.1 ∈ Sinf := (Finset.mem_product.mp (Finset.inl_mem_disjSum.mp hidx)).1
        exact ⟨(hEinf p hp).1, (hEinf p hp).2.1⟩
      · have hp : p.1 ∈ Sfin := (Finset.mem_product.mp (Finset.inr_mem_disjSum.mp hidx)).1
        exact ⟨(hEfin p hp).1, (hEfin p hp).2.1⟩)
  have hE_rank_ns : Module.finrank K E ≤ D ^ (n * s) :=
    hE_rank.trans (Nat.pow_le_pow_right hD hI_card)
  obtain ⟨G, _, _, _, _, ι, hG_rank⟩ :=
    exists_galoisClosure_finrank_le (K := K) (E := E) hE_rank_ns
  -- Build `S_K` and `S_G = liftPlaces K S_K`
  let toInf : InfinitePlace K → Place K := Sum.inr
  let toFin : FinitePlace K → Place K := Sum.inl ∘ FinitePlace.equivHeightOneSpectrum
  let S_K : Finset (Place K) := Sinf.image toInf ∪ Sfin.image toFin
  let S_G : Finset (Place G) := liftPlaces K S_K
  have hSG_eq_biUnion : S_G = S_K.biUnion (placesAbove K G) := by
    ext u; simp [S_G, mem_liftPlaces, mem_placesAbove]
  have hSG_ne : S_G.Nonempty := by
    rcases hne_or with ⟨v, hv⟩ | ⟨v, hv⟩
    · obtain ⟨u, hu⟩ := placesAbove_nonempty (E := G) K (toInf v)
      exact ⟨u, mem_liftPlaces.mpr (by
        rw [mem_placesAbove.mp hu]
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem toInf hv))⟩
    · obtain ⟨u, hu⟩ := placesAbove_nonempty (E := G) K (toFin v)
      exact ⟨u, mem_liftPlaces.mpr (by
        rw [mem_placesAbove.mp hu]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem toFin hv))⟩
  have hSG_card : S_G.card ≤ s_G := by
    have hSK_card : S_K.card ≤ s := by
      calc S_K.card ≤ (Sinf.image toInf).card + (Sfin.image toFin).card := Finset.card_union_le _ _
        _ ≤ Sinf.card + Sfin.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ s := hcard
    have hfib (v : Place K) : (placesAbove K G v).card ≤ Module.finrank K G := by
      calc (placesAbove K G v).card = ∑ _u ∈ placesAbove K G v, 1 := by simp
        _ ≤ ∑ u ∈ placesAbove K G v, localDeg K u :=
            Finset.sum_le_sum fun u _ ↦ localDeg_pos K u
        _ = Module.finrank K G := sum_localDeg_placesAbove K v
    calc S_G.card ≤ ∑ v ∈ S_K, (placesAbove K G v).card := by
          rw [hSG_eq_biUnion]; exact Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ S_K, Module.finrank K G := Finset.sum_le_sum fun v _ ↦ hfib v
      _ = S_K.card * Module.finrank K G := by simp
      _ ≤ s * (D ^ (n * s)).factorial := Nat.mul_le_mul hSK_card hG_rank
      _ ≤ s_G := le_max_right 1 _
  -- Helper: pick nonzero pivot coordinate for any nonzero linear form
  have hpick_pivot (a : AbsoluteValue K ℝ) (i : Fin n) (hnonzero : L a i ≠ 0) :
      ∃ k : Fin n, L a i (Pi.single k 1) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hnonzero
    refine LinearMap.ext fun y ↦ ?_
    rw [show y = ∑ j : Fin n, y j • Pi.single j (1 : F) by
      ext m; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    simp [map_smul, hall]
  -- Choose pivot indices and construct normalized forms `b_inf`, `b_fin` with entries in `E`
  have hkInf_ex (v : InfinitePlace K) (i : Fin n) :
      ∃ k : Fin n, v ∈ Sinf → L v.1 i (Pi.single k 1) ≠ 0 := by
    by_cases hv : v ∈ Sinf
    · obtain ⟨k, hk⟩ := hpick_pivot v.1 i ((hLInf v hv).ne_zero i)
      exact ⟨k, fun _ ↦ hk⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ (hv h).elim⟩
  have hkFin_ex (v : FinitePlace K) (i : Fin n) :
      ∃ k : Fin n, v ∈ Sfin → L v.1 i (Pi.single k 1) ≠ 0 := by
    by_cases hv : v ∈ Sfin
    · obtain ⟨k, hk⟩ := hpick_pivot v.1 i ((hLFin v hv).ne_zero i)
      exact ⟨k, fun _ ↦ hk⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ (hv h).elim⟩
  choose kInf hkInf using hkInf_ex
  choose kFin hkFin using hkFin_ex
  let bInf (v : InfinitePlace K) (hv : v ∈ Sinf) (i j : Fin n) : E :=
    ⟨L v.1 i (Pi.single j 1) / L v.1 i (Pi.single (kInf v i) 1), by
      have hmem1 := (hEinf (v, i) hv).2.2 j (kInf v i) (hkInf v i hv)
      have hidx : Sum.inl (v, i) ∈ I :=
        Finset.inl_mem_disjSum.mpr (Finset.mem_product.mpr ⟨hv, Finset.mem_univ i⟩)
      exact hE_ge (Sum.inl (v, i)) hidx hmem1⟩
  let bFin (v : FinitePlace K) (hv : v ∈ Sfin) (i j : Fin n) : E :=
    ⟨L v.1 i (Pi.single j 1) / L v.1 i (Pi.single (kFin v i) 1), by
      have hmem1 := (hEfin (v, i) hv).2.2 j (kFin v i) (hkFin v i hv)
      have hidx : Sum.inr (v, i) ∈ I :=
        Finset.inr_mem_disjSum.mpr (Finset.mem_product.mpr ⟨hv, Finset.mem_univ i⟩)
      exact hE_ge (Sum.inr (v, i)) hidx hmem1⟩
  -- Galois lifts `σInf`, `σFin` matching `(w v.1).under E` on `placesAbove K G`
  have hσInf_ex (v : InfinitePlace K) :
      ∃ σ : Place G → (G ≃ₐ[K] G), v ∈ Sinf →
        ∀ u ∈ placesAbove K G (Sum.inr v), ∀ y : E,
          normAbs u (σ u (ι y)) =
            (((w v.1).under E y) ^ v.mult) ^ ((localDeg K u : ℝ) / Module.finrank ℚ G) := by
    by_cases hv : v ∈ Sinf
    · have _ : (w v.1).LiesOver v.1 := hwInf v hv
      have _ : ((w v.1).under E).LiesOver v.1 := (AbsoluteValue.under_liesOver_iff E).mpr ‹_›
      obtain ⟨σ, hσ⟩ := exists_galois_lift_infinite ι v ((w v.1).under E)
      exact ⟨σ, fun _ ↦ hσ⟩
    · exact ⟨fun _ ↦ AlgEquiv.refl, fun h ↦ (hv h).elim⟩
  have hσFin_ex (v : FinitePlace K) :
      ∃ σ : Place G → (G ≃ₐ[K] G), v ∈ Sfin →
        ∀ u ∈ placesAbove K G (Sum.inl (FinitePlace.equivHeightOneSpectrum v)), ∀ y : E,
          normAbs u (σ u (ι y)) =
            ((w v.1).under E y) ^ ((localDeg K u : ℝ) / Module.finrank ℚ G) := by
    by_cases hv : v ∈ Sfin
    · have _ : (w v.1).LiesOver v.1 := hwFin v hv
      have _ : ((w v.1).under E).LiesOver v.1 := (AbsoluteValue.under_liesOver_iff E).mpr ‹_›
      obtain ⟨σ, hσ⟩ := exists_galois_lift_finite ι v ((w v.1).under E)
      exact ⟨σ, fun _ ↦ hσ⟩
    · exact ⟨fun _ ↦ AlgEquiv.refl, fun h ↦ (hv h).elim⟩
  choose σInf hσInf using hσInf_ex
  choose σFin hσFin using hσFin_ex
  -- Define lifted forms `L_G` on `Place G`
  let L_G : Place G → Fin n → Fin n → G := fun u ↦
    match placeDown K u with
    | Sum.inr v =>
        if hv : v ∈ Sinf then fun i j ↦ σInf v u (ι (bInf v hv i j))
        else coordForms G n u
    | Sum.inl q =>
        let v := FinitePlace.equivHeightOneSpectrum.symm q
        if hv : v ∈ Sfin then fun i j ↦ σFin v u (ι (bFin v hv i j))
        else coordForms G n u
  have hLG_inf (v : InfinitePlace K) (hv : v ∈ Sinf) (u : Place G)
      (hu : u ∈ placesAbove K G (Sum.inr v)) :
      L_G u = fun i j ↦ σInf v u (ι (bInf v hv i j)) := by
    simp only [L_G, mem_placesAbove.mp hu, hv, ↓reduceDIte]
  have hLG_fin (v : FinitePlace K) (hv : v ∈ Sfin) (u : Place G)
      (hu : u ∈ placesAbove K G (Sum.inl (FinitePlace.equivHeightOneSpectrum v))) :
      L_G u = fun i j ↦ σFin v u (ι (bFin v hv i j)) := by
    simp only [L_G, mem_placesAbove.mp hu, Equiv.symm_apply_apply, hv, ↓reduceDIte]
  have hLG_out (u : Place G) (hu : u ∉ S_G) : L_G u = coordForms G n u := by
    have hnot : placeDown K u ∉ S_K := by simpa [S_G, mem_liftPlaces] using hu
    dsimp only [L_G]
    cases hd : placeDown K u with
    | inr v =>
      have hv : v ∉ Sinf := fun h ↦
        hnot (hd ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem toInf h))
      simp [hv]
    | inl q =>
      have hv : FinitePlace.equivHeightOneSpectrum.symm q ∉ Sfin := fun h ↦ by
        apply hnot
        rw [hd]
        refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, h, ?_⟩)
        simp [toFin]
      simp [hv]
  -- Determinant factorization `det(A_v) = (∏ i, a_{v,i}) * (det(b_v) : F)`
  have hdet_inf_eq (v : InfinitePlace K) (hv : v ∈ Sinf) :
      (Matrix.of fun i j : Fin n ↦ L v.1 i (Pi.single j 1)).det =
        (∏ i : Fin n, L v.1 i (Pi.single (kInf v i) 1)) *
          ((Matrix.of (bInf v hv)).det : F) := by
    have hmat :
        (Matrix.of fun i j : Fin n ↦ L v.1 i (Pi.single j 1)) =
          Matrix.diagonal (fun i : Fin n ↦ L v.1 i (Pi.single (kInf v i) 1)) *
            (E.val.toRingHom.mapMatrix (Matrix.of (bInf v hv))) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.diagonal_mul, RingHom.mapMatrix_apply, Matrix.map_apply]
      change L v.1 i (Pi.single j 1) =
        L v.1 i (Pi.single (kInf v i) 1) *
          (L v.1 i (Pi.single j 1) / L v.1 i (Pi.single (kInf v i) 1))
      exact (mul_div_cancel₀ _ (hkInf v i hv)).symm
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det]
    rfl
  have hdet_fin_eq (v : FinitePlace K) (hv : v ∈ Sfin) :
      (Matrix.of fun i j : Fin n ↦ L v.1 i (Pi.single j 1)).det =
        (∏ i : Fin n, L v.1 i (Pi.single (kFin v i) 1)) *
          ((Matrix.of (bFin v hv)).det : F) := by
    have hmat :
        (Matrix.of fun i j : Fin n ↦ L v.1 i (Pi.single j 1)) =
          Matrix.diagonal (fun i : Fin n ↦ L v.1 i (Pi.single (kFin v i) 1)) *
            (E.val.toRingHom.mapMatrix (Matrix.of (bFin v hv))) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.diagonal_mul, RingHom.mapMatrix_apply, Matrix.map_apply]
      change L v.1 i (Pi.single j 1) =
        L v.1 i (Pi.single (kFin v i) 1) *
          (L v.1 i (Pi.single j 1) / L v.1 i (Pi.single (kFin v i) 1))
      exact (mul_div_cancel₀ _ (hkFin v i hv)).symm
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal, ← RingHom.map_det]
    rfl
  -- Verify `LinearIndependent G (L_G u)` for all `u`
  have hLG_li (u : Place G) : LinearIndependent G (L_G u) := by
    have hli_of_det : ∀ (A : Fin n → Fin n → G), (Matrix.of A).det ≠ 0 → LinearIndependent G A :=
      fun A hdet ↦ by
        have hunit : IsUnit ((Pi.basisFun G (Fin n)).det A) := by
          rw [Pi.basisFun_det_apply]; exact isUnit_iff_ne_zero.mpr hdet
        exact ((Module.Basis.is_basis_iff_det (Pi.basisFun G (Fin n))).mpr hunit).1
    by_cases hu : u ∈ S_G
    · have hmemK : placeDown K u ∈ S_K := mem_liftPlaces.mp hu
      rcases Finset.mem_union.mp hmemK with hinf | hfin
      · obtain ⟨v, hv, hdv⟩ := Finset.mem_image.mp hinf
        have hu' : u ∈ placesAbove K G (Sum.inr v) := mem_placesAbove.mpr hdv.symm
        rw [hLG_inf v hv u hu']
        refine hli_of_det _ ?_
        have hmap : Matrix.of (fun i j ↦ σInf v u (ι (bInf v hv i j))) =
            ((σInf v u).toRingHom.comp ι.toRingHom).mapMatrix (Matrix.of (bInf v hv)) := by
          ext i j; simp
        rw [hmap, ← RingHom.map_det]
        have hbdet : (Matrix.of (bInf v hv)).det ≠ 0 := fun h0 ↦ by
          have hA := det_matrix_of_dual_ne_zero (hLInf v hv)
          rw [hdet_inf_eq v hv, h0, ZeroMemClass.coe_zero, mul_zero] at hA
          exact hA rfl
        exact (map_ne_zero_iff _ (RingHom.injective _)).mpr hbdet
      · obtain ⟨v, hv, hdv⟩ := Finset.mem_image.mp hfin
        have hu' : u ∈ placesAbove K G (Sum.inl (FinitePlace.equivHeightOneSpectrum v)) :=
          mem_placesAbove.mpr hdv.symm
        rw [hLG_fin v hv u hu']
        refine hli_of_det _ ?_
        have hmap : Matrix.of (fun i j ↦ σFin v u (ι (bFin v hv i j))) =
            ((σFin v u).toRingHom.comp ι.toRingHom).mapMatrix (Matrix.of (bFin v hv)) := by
          ext i j; simp
        rw [hmap, ← RingHom.map_det]
        have hbdet : (Matrix.of (bFin v hv)).det ≠ 0 := fun h0 ↦ by
          have hA := det_matrix_of_dual_ne_zero (hLFin v hv)
          rw [hdet_fin_eq v hv, h0, ZeroMemClass.coe_zero, mul_zero] at hA
          exact hA rfl
        exact (map_ne_zero_iff _ (RingHom.injective _)).mpr hbdet
    · rw [hLG_out u hu]
      refine hli_of_det _ ?_
      have hmat : Matrix.of (coordForms G n u) = (1 : Matrix (Fin n) (Fin n) G) := by
        ext i j; rw [Matrix.of_apply, coordForms_apply, Matrix.one_apply, Pi.single_apply]
        by_cases hij : i = j <;> simp [hij, eq_comm]
      rw [hmat, Matrix.det_one]
      exact one_ne_zero
  -- Verify `∃ j, L_G u i j = 1` for all `u ∈ S_G`
  have hLG_norm (u : Place G) (hu : u ∈ S_G) (i : Fin n) : ∃ j : Fin n, L_G u i j = 1 := by
    rcases Finset.mem_union.mp (mem_liftPlaces.mp hu) with hinf | hfin
    · obtain ⟨v, hv, hdv⟩ := Finset.mem_image.mp hinf
      rw [hLG_inf v hv u (mem_placesAbove.mpr hdv.symm)]
      refine ⟨kInf v i, ?_⟩
      have h1 : bInf v hv i (kInf v i) = 1 := Subtype.ext (div_self (hkInf v i hv))
      simp [h1]
    · obtain ⟨v, hv, hdv⟩ := Finset.mem_image.mp hfin
      rw [hLG_fin v hv u (mem_placesAbove.mpr hdv.symm)]
      refine ⟨kFin v i, ?_⟩
      have h1 : bFin v hv i (kFin v i) = 1 := Subtype.ext (div_self (hkFin v i hv))
      simp [h1]
  -- Verify `twistedHeight (coordForms G n) 0 1 (L_G u i) ≤ M` for all `u ∈ S_G`
  have hAlgQF : Algebra.IsAlgebraic ℚ F := Algebra.IsAlgebraic.trans ℚ K F
  have hLG_ht (u : Place G) (hu : u ∈ S_G) (i : Fin n) :
      twistedHeight (coordForms G n) 0 1 (L_G u i) ≤ M := by
    have hrow_ne : L_G u i ≠ 0 := (hLG_li u).ne_zero i
    rw [twistedHeight_coordForms_zero hrow_ne, one_div, ← absoluteProjectiveTupleHeight_eq]
    rcases Finset.mem_union.mp (mem_liftPlaces.mp hu) with hinf | hfin
    · obtain ⟨v, hv, hdv⟩ := Finset.mem_image.mp hinf
      rw [hLG_inf v hv u (mem_placesAbove.mpr hdv.symm)]
      dsimp only
      have hcomp1 : (fun j : Fin n ↦ σInf v u (ι (bInf v hv i j))) =
          ((σInf v u).toRingHom.comp ι.toRingHom) ∘ (bInf v hv i) := rfl
      rw [hcomp1, absoluteProjectiveTupleHeight_comp,
        ← absoluteProjectiveTupleHeight_comp E.val.toRingHom]
      have hcomp2 : (E.val.toRingHom ∘ bInf v hv i) =
          (L v.1 i (Pi.single (kInf v i) 1))⁻¹ • (fun j : Fin n ↦ L v.1 i (Pi.single j 1)) := by
        ext j
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
        change L v.1 i (Pi.single j 1) / L v.1 i (Pi.single (kInf v i) 1) = _
        rw [div_eq_inv_mul]
      rw [hcomp2, absoluteProjectiveTupleHeight_smul _ (inv_ne_zero (hkInf v i hv))
        (hAlgQF.isAlgebraic _), ← LinearMap.absMulHeight_def]
      exact hMInf v hv i
    · obtain ⟨v, hv, hdv⟩ := Finset.mem_image.mp hfin
      rw [hLG_fin v hv u (mem_placesAbove.mpr hdv.symm)]
      dsimp only
      have hcomp1 : (fun j : Fin n ↦ σFin v u (ι (bFin v hv i j))) =
          ((σFin v u).toRingHom.comp ι.toRingHom) ∘ (bFin v hv i) := rfl
      rw [hcomp1, absoluteProjectiveTupleHeight_comp,
        ← absoluteProjectiveTupleHeight_comp E.val.toRingHom]
      have hcomp2 : (E.val.toRingHom ∘ bFin v hv i) =
          (L v.1 i (Pi.single (kFin v i) 1))⁻¹ • (fun j : Fin n ↦ L v.1 i (Pi.single j 1)) := by
        ext j
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
        change L v.1 i (Pi.single j 1) / L v.1 i (Pi.single (kFin v i) 1) = _
        rw [div_eq_inv_mul]
      rw [hcomp2, absoluteProjectiveTupleHeight_smul _ (inv_ne_zero (hkFin v i hv))
        (hAlgQF.isAlgebraic _), ← LinearMap.absMulHeight_def]
      exact hMFin v hv i
  -- Apply single-number-field covering over `G` and descend every hyperplane to `K`
  obtain ⟨ℋ_G, hℋG_card, hℋG_ne, hℋG_cov⟩ :=
    hNF_thm G S_G hSG_ne hSG_card M hM1 L_G hLG_li hLG_out hLG_norm hLG_ht
  have hdesc_ex (ψ : Module.Dual G (Fin n → G)) :
      ∃ φ : Module.Dual K (Fin n → K), ψ ≠ 0 →
        φ ≠ 0 ∧ ∀ x : Fin n → K, ψ (liftVec K G x) = 0 → φ x = 0 := by
    by_cases hψ : ψ = 0
    · exact ⟨0, fun h ↦ (h hψ).elim⟩
    · obtain ⟨φ, hφ1, hφ2⟩ := exists_dual_descent (K := K) (G := G) hψ
      exact ⟨φ, fun _ ↦ ⟨hφ1, hφ2⟩⟩
  choose desc hdesc using hdesc_ex
  let ℋ : Finset (Module.Dual K (Fin n → K)) := ℋ_G.image desc
  refine ⟨ℋ, Finset.card_image_le.trans hℋG_card, fun φ hφ ↦ ?_, fun p hBM hineq ↦ ?_⟩
  · obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp hφ
    exact (hdesc ψ (hℋG_ne ψ hψ)).1
  -- Convert projective point `p` and inequality to `x_G := liftVec K G p.rep` on `G`
  set x : Fin n → K := p.rep
  have hx_ne : x ≠ 0 := p.rep_ne_zero
  set x_G : Fin n → G := liftVec K G x
  have hxG_ne : x_G ≠ 0 := by
    rw [ne_eq, liftVec_eq_zero_iff]
    exact hx_ne
  have hQ_eq : twistedHeight (coordForms G n) 0 1 x_G = p.absMulHeight := by
    rw [twistedHeight_coordForms_zero hxG_ne, one_div, ← absoluteProjectiveTupleHeight_eq,
      p.absMulHeight_eq_absoluteProjectiveTupleHeight]
    have hcomp : x_G = (algebraMap K G) ∘ x := by ext j; simp [x_G, liftVec_apply]
    rw [hcomp, absoluteProjectiveTupleHeight_comp]
  -- Helper: split product over `S_G` into `Sinf` and `Sfin` fibers
  have hprod_SG_split (f : Place G → ℝ) :
      ∏ u ∈ S_G, f u =
        (∏ v ∈ Sinf, ∏ u ∈ placesAbove K G (Sum.inr v), f u) *
          ∏ v ∈ Sfin,
            ∏ u ∈ placesAbove K G (Sum.inl (FinitePlace.equivHeightOneSpectrum v)), f u := by
    have hdisj_fib : Set.PairwiseDisjoint (S_K : Set (Place K)) (placesAbove K G) :=
      fun v₁ _ v₂ _ hne ↦ Finset.disjoint_left.mpr fun u h1 h2 ↦
        hne ((mem_placesAbove.mp h1).symm.trans (mem_placesAbove.mp h2))
    have hdisj_K : Disjoint (Sinf.image toInf) (Sfin.image toFin) :=
      Finset.disjoint_left.mpr fun v h1 h2 ↦ by
        obtain ⟨_, -, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, -, h⟩ := Finset.mem_image.mp h2
        exact Sum.inl_ne_inr h
    rw [hSG_eq_biUnion, Finset.prod_biUnion hdisj_fib, Finset.prod_union hdisj_K,
      Finset.prod_image (g := toInf) (fun _ _ _ _ h ↦ Sum.inr_injective h),
      Finset.prod_image (g := toFin) (fun _ _ _ _ h ↦
        FinitePlace.equivHeightOneSpectrum.injective (Sum.inl_injective h))]
    rfl
  -- Step A: Cancel `LinearMap.absNorm` and pivot factors `L v.1 i (Pi.single (k v i) 1)`
  have hCabs_pos :
      0 < (∏ v ∈ Sinf, (∏ i : Fin n, LinearMap.absNorm (w v.1) (L v.1 i)) ^ v.mult) *
        ∏ v ∈ Sfin, ∏ i : Fin n, LinearMap.absNorm (w v.1) (L v.1 i) :=
    mul_pos (Finset.prod_pos fun v hv ↦ pow_pos
        (Finset.prod_pos fun i _ ↦ LinearMap.absNorm_pos_of_ne_zero _ ((hLInf v hv).ne_zero i)) _)
      (Finset.prod_pos fun v hv ↦
        Finset.prod_pos fun i _ ↦ LinearMap.absNorm_pos_of_ne_zero _ ((hLFin v hv).ne_zero i))
  have hineq_no_abs :
      approxProd Sinf Sfin w L x <
        ((∏ v ∈ Sinf, w v.1 (Matrix.of fun i j : Fin n ↦ L v.1 i (Pi.single j 1)).det ^ v.mult) *
          ∏ v ∈ Sfin, w v.1 (Matrix.of fun i j : Fin n ↦ L v.1 i (Pi.single j 1)).det) *
          p.mulHeight ^ (-(n : ℝ) - ε) := by
    rw [normApproxProd_eq_approxProd_div] at hineq
    have hrhs_eq :
        ((∏ v ∈ Sinf,
            (w v.1 (Matrix.of fun i j : Fin n ↦ L v.1 i (Pi.single j 1)).det /
              ∏ i : Fin n, LinearMap.absNorm (w v.1) (L v.1 i)) ^ v.mult) *
          ∏ v ∈ Sfin,
            w v.1 (Matrix.of fun i j : Fin n ↦ L v.1 i (Pi.single j 1)).det /
              ∏ i : Fin n, LinearMap.absNorm (w v.1) (L v.1 i)) =
          ((∏ v ∈ Sinf, w v.1 (Matrix.of fun i j : Fin n ↦ L v.1 i (Pi.single j 1)).det ^ v.mult) *
            ∏ v ∈ Sfin, w v.1 (Matrix.of fun i j : Fin n ↦ L v.1 i (Pi.single j 1)).det) /
            ((∏ v ∈ Sinf, (∏ i : Fin n, LinearMap.absNorm (w v.1) (L v.1 i)) ^ v.mult) *
              ∏ v ∈ Sfin, ∏ i : Fin n, LinearMap.absNorm (w v.1) (L v.1 i)) := by
      simp only [div_pow, Finset.prod_div_distrib, div_mul_div_comm]
    rw [hrhs_eq, div_mul_eq_mul_div] at hineq
    exact (div_lt_div_iff_of_pos_right hCabs_pos).mp hineq
  -- Express evaluations in terms of `bInf`, `bFin` over `E`
  have heval_inf (v : InfinitePlace K) (hv : v ∈ Sinf) (i : Fin n) :
      L v.1 i (fun j ↦ algebraMap K F (x j)) =
        L v.1 i (Pi.single (kInf v i) 1) * ((bInf v hv i ⬝ᵥ liftVec K E x : E) : F) := by
    have hxF : (fun j : Fin n ↦ algebraMap K F (x j)) =
        ∑ j : Fin n, algebraMap K F (x j) • Pi.single j (1 : F) := by
      ext m
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    conv_lhs => rw [hxF, map_sum]
    rw [show ((bInf v hv i ⬝ᵥ liftVec K E x : E) : F) = E.val (bInf v hv i ⬝ᵥ liftVec K E x) from
      rfl]
    simp only [map_smul, smul_eq_mul, dotProduct, liftVec_apply, map_sum, map_mul, AlgHom.commutes,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change algebraMap K F (x j) * L v.1 i (Pi.single j 1) =
      L v.1 i (Pi.single (kInf v i) 1) *
        (L v.1 i (Pi.single j 1) / L v.1 i (Pi.single (kInf v i) 1) * algebraMap K F (x j))
    rw [← mul_assoc, mul_div_cancel₀ _ (hkInf v i hv), mul_comm]
  have heval_fin (v : FinitePlace K) (hv : v ∈ Sfin) (i : Fin n) :
      L v.1 i (fun j ↦ algebraMap K F (x j)) =
        L v.1 i (Pi.single (kFin v i) 1) * ((bFin v hv i ⬝ᵥ liftVec K E x : E) : F) := by
    have hxF : (fun j : Fin n ↦ algebraMap K F (x j)) =
        ∑ j : Fin n, algebraMap K F (x j) • Pi.single j (1 : F) := by
      ext m
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    conv_lhs => rw [hxF, map_sum]
    rw [show ((bFin v hv i ⬝ᵥ liftVec K E x : E) : F) = E.val (bFin v hv i ⬝ᵥ liftVec K E x) from
      rfl]
    simp only [map_smul, smul_eq_mul, dotProduct, liftVec_apply, map_sum, map_mul, AlgHom.commutes,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change algebraMap K F (x j) * L v.1 i (Pi.single j 1) =
      L v.1 i (Pi.single (kFin v i) 1) *
        (L v.1 i (Pi.single j 1) / L v.1 i (Pi.single (kFin v i) 1) * algebraMap K F (x j))
    rw [← mul_assoc, mul_div_cancel₀ _ (hkFin v i hv), mul_comm]
  have hCpiv_pos :
      0 < (∏ v ∈ Sinf, (∏ i : Fin n, w v.1 (L v.1 i (Pi.single (kInf v i) 1))) ^ v.mult) *
        ∏ v ∈ Sfin, ∏ i : Fin n, w v.1 (L v.1 i (Pi.single (kFin v i) 1)) :=
    mul_pos (Finset.prod_pos fun v hv ↦ pow_pos
        (Finset.prod_pos fun i _ ↦ (w v.1).pos (hkInf v i hv)) _)
      (Finset.prod_pos fun v hv ↦ Finset.prod_pos fun i _ ↦ (w v.1).pos (hkFin v i hv))
  -- Use `Finset.prod_attach` to avoid dependent membership in `lhsE` and `detE`
  let lhsInf : ℝ := ∏ v ∈ Sinf.attach,
    (∏ i : Fin n, (w v.1.1).under E (bInf v.1 v.2 i ⬝ᵥ liftVec K E x) /
      ⨆ j : Fin n, v.1 (x j)) ^ v.1.mult
  let lhsFin : ℝ := ∏ v ∈ Sfin.attach,
    ∏ i : Fin n, (w v.1.1).under E (bFin v.1 v.2 i ⬝ᵥ liftVec K E x) /
      ⨆ j : Fin n, v.1 (x j)
  let detInf : ℝ := ∏ v ∈ Sinf.attach, ((w v.1.1).under E (Matrix.of (bInf v.1 v.2)).det) ^ v.1.mult
  let detFin : ℝ := ∏ v ∈ Sfin.attach, (w v.1.1).under E (Matrix.of (bFin v.1 v.2)).det
  have hineq_E : lhsInf * lhsFin < (detInf * detFin) * p.mulHeight ^ (-(n : ℝ) - ε) := by
    have hlhs_fac :
        approxProd Sinf Sfin w L x =
          ((∏ v ∈ Sinf, (∏ i : Fin n, w v.1 (L v.1 i (Pi.single (kInf v i) 1))) ^ v.mult) *
            ∏ v ∈ Sfin, ∏ i : Fin n, w v.1 (L v.1 i (Pi.single (kFin v i) 1))) *
            (lhsInf * lhsFin) := by
      rw [approxProd_def]
      have h1 :
          (∏ v ∈ Sinf, (∏ i : Fin n, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) /
              ⨆ j, v (x j)) ^ v.mult) =
            (∏ v ∈ Sinf, (∏ i : Fin n, w v.1 (L v.1 i (Pi.single (kInf v i) 1))) ^ v.mult) *
              lhsInf := by
        rw [← Finset.prod_attach Sinf (fun v ↦ (∏ i : Fin n, w v.1
            (L v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)) ^ v.mult),
          ← Finset.prod_attach Sinf (fun v ↦
            (∏ i : Fin n, w v.1 (L v.1 i (Pi.single (kInf v i) 1))) ^ v.mult)]
        simp only [lhsInf, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        rw [← mul_pow, ← Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [heval_inf v.1 v.2 i, map_mul, mul_div_assoc]
        rfl
      have h2 :
          (∏ v ∈ Sfin, ∏ i : Fin n, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j)) /
              ⨆ j, v (x j)) =
            (∏ v ∈ Sfin, ∏ i : Fin n, w v.1 (L v.1 i (Pi.single (kFin v i) 1))) * lhsFin := by
        rw [← Finset.prod_attach Sfin (fun v ↦ ∏ i : Fin n, w v.1
            (L v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)),
          ← Finset.prod_attach Sfin (fun v ↦
            ∏ i : Fin n, w v.1 (L v.1 i (Pi.single (kFin v i) 1)))]
        simp only [lhsFin, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [heval_fin v.1 v.2 i, map_mul, mul_div_assoc]
        rfl
      rw [h1, h2]; ring
    have hdet_fac :
        (∏ v ∈ Sinf, w v.1 (Matrix.of fun i j : Fin n ↦ L v.1 i (Pi.single j 1)).det ^ v.mult) *
          ∏ v ∈ Sfin, w v.1 (Matrix.of fun i j : Fin n ↦ L v.1 i (Pi.single j 1)).det =
          ((∏ v ∈ Sinf, (∏ i : Fin n, w v.1 (L v.1 i (Pi.single (kInf v i) 1))) ^ v.mult) *
            ∏ v ∈ Sfin, ∏ i : Fin n, w v.1 (L v.1 i (Pi.single (kFin v i) 1))) *
            (detInf * detFin) := by
      have h1 :
          (∏ v ∈ Sinf, w v.1 (Matrix.of fun i j : Fin n ↦ L v.1 i (Pi.single j 1)).det ^ v.mult) =
            (∏ v ∈ Sinf, (∏ i : Fin n, w v.1 (L v.1 i (Pi.single (kInf v i) 1))) ^ v.mult) *
              detInf := by
        rw [← Finset.prod_attach Sinf (fun v ↦
            w v.1 (Matrix.of fun i j : Fin n ↦ L v.1 i (Pi.single j 1)).det ^ v.mult),
          ← Finset.prod_attach Sinf (fun v ↦
            (∏ i : Fin n, w v.1 (L v.1 i (Pi.single (kInf v i) 1))) ^ v.mult)]
        simp only [detInf, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        rw [hdet_inf_eq v.1 v.2, map_mul, _root_.map_prod, mul_pow]
        rfl
      have h2 :
          (∏ v ∈ Sfin, w v.1 (Matrix.of fun i j : Fin n ↦ L v.1 i (Pi.single j 1)).det) =
            (∏ v ∈ Sfin, ∏ i : Fin n, w v.1 (L v.1 i (Pi.single (kFin v i) 1))) * detFin := by
        rw [← Finset.prod_attach Sfin (fun v ↦
            w v.1 (Matrix.of fun i j : Fin n ↦ L v.1 i (Pi.single j 1)).det),
          ← Finset.prod_attach Sfin (fun v ↦
            ∏ i : Fin n, w v.1 (L v.1 i (Pi.single (kFin v i) 1)))]
        simp only [detFin, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        rw [hdet_fin_eq v.1 v.2, map_mul, _root_.map_prod]
        rfl
      rw [h1, h2]; ring
    rw [hlhs_fac, hdet_fac] at hineq_no_abs
    exact lt_of_mul_lt_mul_left
      (hineq_no_abs.trans_eq (mul_assoc _ (detInf * detFin) _)) hCpiv_pos.le
  -- Step B: Match `(lhsInf * lhsFin) ^ [K : ℚ]⁻¹` and `(detInf * detFin) ^ [K : ℚ]⁻¹` with `G`
  have hlhs_G_eq :
      (∏ u ∈ S_G, ∏ i : Fin n, normAbs u (L_G u i ⬝ᵥ x_G) / ⨆ j : Fin n, normAbs u (x_G j)) =
        (lhsInf * lhsFin) ^ (Module.finrank ℚ K : ℝ)⁻¹ := by
    rw [hprod_SG_split, Real.mul_rpow (Finset.prod_nonneg fun v _ ↦ pow_nonneg
        (Finset.prod_nonneg fun _ _ ↦ div_nonneg (apply_nonneg _ _)
          (Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)) _)
      (Finset.prod_nonneg fun v _ ↦ Finset.prod_nonneg fun _ _ ↦
        div_nonneg (apply_nonneg _ _) (Real.iSup_nonneg fun _ ↦ apply_nonneg _ _))]
    congr 1
    · rw [← Finset.prod_attach Sinf, finset_prod_rpow _ _ (fun v _ ↦ pow_nonneg
        (Finset.prod_nonneg fun _ _ ↦ div_nonneg (apply_nonneg _ _)
          (Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)) _)]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      have hv_nn : 0 ≤ (∏ i : Fin n,
          (w v.1.1).under E (bInf v.1 v.2 i ⬝ᵥ liftVec K E x) / ⨆ j : Fin n, v.1 (x j)) ^
            v.1.mult :=
        pow_nonneg (Finset.prod_nonneg fun _ _ ↦ div_nonneg (apply_nonneg _ _)
          (Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)) _
      rw [← prod_rpow_localDeg_div_finrank_rat (K := K) (G := G) hv_nn (Sum.inr v.1)]
      refine Finset.prod_congr rfl fun u hu ↦ ?_
      have hexp_pos : 0 < ((localDeg K u : ℝ) / (Module.finrank ℚ G : ℝ)) :=
        div_pos (Nat.cast_pos.mpr (localDeg_pos K u)) (Nat.cast_pos.mpr Module.finrank_pos)
      have hdot (i : Fin n) :
          L_G u i ⬝ᵥ x_G = σInf v.1 u (ι (bInf v.1 v.2 i ⬝ᵥ liftVec K E x)) := by
        rw [hLG_inf v.1 v.2 u hu]
        simp only [dotProduct, x_G, liftVec_apply, map_sum, map_mul, AlgHom.commutes,
          AlgEquiv.commutes]
      have hx_sup :
          (⨆ j : Fin n, normAbs u (x_G j)) =
            ((⨆ j : Fin n, v.1 (x j)) ^ v.1.mult) ^
              ((localDeg K u : ℝ) / (Module.finrank ℚ G : ℝ)) := by
        have hcoord (j : Fin n) :
            normAbs u (x_G j) =
              (v.1 (x j) ^ v.1.mult) ^ ((localDeg K u : ℝ) / (Module.finrank ℚ G : ℝ)) := by
          have hxj : x_G j = σInf v.1 u (ι (algebraMap K E (x j))) := by
            simp [x_G, liftVec_apply]
          rw [hxj, hσInf v.1 v.2 u hu]
          have _ : (w v.1.1).LiesOver v.1.1 := hwInf v.1 v.2
          have hwv : (w v.1.1).under E (algebraMap K E (x j)) = v.1 (x j) := by
            change w v.1.1 (algebraMap K F (x j)) = v.1 (x j)
            exact congrArg (fun a : AbsoluteValue K ℝ ↦ a (x j))
              (AbsoluteValue.LiesOver.under_eq (w v.1.1) v.1.1)
          rw [hwv]
        simp_rw [hcoord]
        have hnn (j : Fin n) : 0 ≤ v.1 (x j) := apply_nonneg _ _
        refine le_antisymm ?_ ?_
        · refine Real.iSup_le (fun j ↦ ?_) (Real.rpow_nonneg (pow_nonneg
            (Real.iSup_nonneg hnn) _) _)
          exact Real.rpow_le_rpow (pow_nonneg (hnn j) _)
            (pow_le_pow_left₀ (hnn j)
              (le_ciSup (f := fun k ↦ v.1 (x k)) (Set.finite_range _).bddAbove j) _) hexp_pos.le
        · obtain ⟨j₀, hj₀⟩ := (Finset.univ : Finset (Fin n)).exists_max_image (fun k ↦ v.1 (x k))
            ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          have hsup_eq : (⨆ j : Fin n, v.1 (x j)) = v.1 (x j₀) :=
            le_antisymm (Real.iSup_le (fun j ↦ hj₀.2 j (Finset.mem_univ j)) (hnn j₀))
              (le_ciSup (f := fun k ↦ v.1 (x k)) (Set.finite_range _).bddAbove j₀)
          rw [hsup_eq]
          exact le_ciSup (f := fun j ↦ (v.1 (x j) ^ v.1.mult) ^
            ((localDeg K u : ℝ) / (Module.finrank ℚ G : ℝ))) (Set.finite_range _).bddAbove j₀
      rw [hx_sup, ← Finset.prod_pow, finset_prod_rpow _ _ (fun _ _ ↦ pow_nonneg
        (div_nonneg (apply_nonneg _ _) (Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)) _)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hdot i, hσInf v.1 v.2 u hu, div_pow, Real.div_rpow (pow_nonneg (apply_nonneg _ _) _)
        (pow_nonneg (Real.iSup_nonneg fun _ ↦ apply_nonneg _ _) _)]
    · rw [← Finset.prod_attach Sfin, finset_prod_rpow _ _ (fun v _ ↦
        Finset.prod_nonneg fun _ _ ↦ div_nonneg (apply_nonneg _ _)
          (Real.iSup_nonneg fun _ ↦ apply_nonneg _ _))]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      have hv_nn : 0 ≤ ∏ i : Fin n,
          (w v.1.1).under E (bFin v.1 v.2 i ⬝ᵥ liftVec K E x) / ⨆ j : Fin n, v.1 (x j) :=
        Finset.prod_nonneg fun _ _ ↦ div_nonneg (apply_nonneg _ _)
          (Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
      rw [← prod_rpow_localDeg_div_finrank_rat (K := K) (G := G) hv_nn
        (Sum.inl (FinitePlace.equivHeightOneSpectrum v.1))]
      refine Finset.prod_congr rfl fun u hu ↦ ?_
      have hexp_pos : 0 < ((localDeg K u : ℝ) / (Module.finrank ℚ G : ℝ)) :=
        div_pos (Nat.cast_pos.mpr (localDeg_pos K u)) (Nat.cast_pos.mpr Module.finrank_pos)
      have hdot (i : Fin n) :
          L_G u i ⬝ᵥ x_G = σFin v.1 u (ι (bFin v.1 v.2 i ⬝ᵥ liftVec K E x)) := by
        rw [hLG_fin v.1 v.2 u hu]
        simp only [dotProduct, x_G, liftVec_apply, map_sum, map_mul, AlgHom.commutes,
          AlgEquiv.commutes]
      have hx_sup :
          (⨆ j : Fin n, normAbs u (x_G j)) =
            (⨆ j : Fin n, v.1 (x j)) ^ ((localDeg K u : ℝ) / (Module.finrank ℚ G : ℝ)) := by
        have hcoord (j : Fin n) :
            normAbs u (x_G j) = v.1 (x j) ^ ((localDeg K u : ℝ) / (Module.finrank ℚ G : ℝ)) := by
          have hxj : x_G j = σFin v.1 u (ι (algebraMap K E (x j))) := by
            simp [x_G, liftVec_apply]
          rw [hxj, hσFin v.1 v.2 u hu]
          have _ : (w v.1.1).LiesOver v.1.1 := hwFin v.1 v.2
          have hwv : (w v.1.1).under E (algebraMap K E (x j)) = v.1 (x j) := by
            change w v.1.1 (algebraMap K F (x j)) = v.1 (x j)
            exact congrArg (fun a : AbsoluteValue K ℝ ↦ a (x j))
              (AbsoluteValue.LiesOver.under_eq (w v.1.1) v.1.1)
          rw [hwv]
        simp_rw [hcoord]
        have hnn (j : Fin n) : 0 ≤ v.1 (x j) := apply_nonneg _ _
        refine le_antisymm ?_ ?_
        · refine Real.iSup_le (fun j ↦ ?_) (Real.rpow_nonneg (Real.iSup_nonneg hnn) _)
          exact Real.rpow_le_rpow (hnn j)
            (le_ciSup (f := fun k ↦ v.1 (x k)) (Set.finite_range _).bddAbove j) hexp_pos.le
        · obtain ⟨j₀, hj₀⟩ := (Finset.univ : Finset (Fin n)).exists_max_image (fun k ↦ v.1 (x k))
            ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          have hsup_eq : (⨆ j : Fin n, v.1 (x j)) = v.1 (x j₀) :=
            le_antisymm (Real.iSup_le (fun j ↦ hj₀.2 j (Finset.mem_univ j)) (hnn j₀))
              (le_ciSup (f := fun k ↦ v.1 (x k)) (Set.finite_range _).bddAbove j₀)
          rw [hsup_eq]
          exact le_ciSup (f := fun j ↦ v.1 (x j) ^
            ((localDeg K u : ℝ) / (Module.finrank ℚ G : ℝ))) (Set.finite_range _).bddAbove j₀
      rw [hx_sup, finset_prod_rpow _ _ (fun _ _ ↦
        div_nonneg (apply_nonneg _ _) (Real.iSup_nonneg fun _ ↦ apply_nonneg _ _))]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [hdot i, hσFin v.1 v.2 u hu, Real.div_rpow (apply_nonneg _ _)
        (Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)]
  have hdet_G_eq :
      deltaL (fun u ↦ Matrix.of (L_G u)) = (detInf * detFin) ^ (Module.finrank ℚ K : ℝ)⁻¹ := by
    have hdelta_prod :
        deltaL (fun u ↦ Matrix.of (L_G u)) = ∏ u ∈ S_G, normAbs u (Matrix.of (L_G u)).det := by
      rw [deltaL_def]
      refine finprod_eq_prod_of_mulSupport_subset _ fun u hu ↦ ?_
      by_contra huS
      have hmat : Matrix.of (L_G u) = (1 : Matrix (Fin n) (Fin n) G) := by
        ext i j; rw [Matrix.of_apply, hLG_out u huS, coordForms_apply, Matrix.one_apply,
          Pi.single_apply]
        by_cases hij : i = j <;> simp [hij, eq_comm]
      exact hu (by simp [hmat])
    rw [hdelta_prod, hprod_SG_split,
      Real.mul_rpow (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (apply_nonneg _ _) _)
        (Finset.prod_nonneg fun _ _ ↦ apply_nonneg _ _)]
    congr 1
    · rw [← Finset.prod_attach Sinf, finset_prod_rpow _ _ (fun _ _ ↦
        pow_nonneg (apply_nonneg _ _) _)]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [← prod_rpow_localDeg_div_finrank_rat (K := K) (G := G)
        (pow_nonneg (apply_nonneg _ _) _) (Sum.inr v.1)]
      refine Finset.prod_congr rfl fun u hu ↦ ?_
      rw [hLG_inf v.1 v.2 u hu]
      have hmap : Matrix.of (fun i j ↦ σInf v.1 u (ι (bInf v.1 v.2 i j))) =
          ((σInf v.1 u).toRingHom.comp ι.toRingHom).mapMatrix (Matrix.of (bInf v.1 v.2)) := by
        ext i j; simp
      rw [hmap, ← RingHom.map_det]
      exact hσInf v.1 v.2 u hu _
    · rw [← Finset.prod_attach Sfin, finset_prod_rpow _ _ (fun _ _ ↦ apply_nonneg _ _)]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      rw [← prod_rpow_localDeg_div_finrank_rat (K := K) (G := G) (apply_nonneg _ _)
        (Sum.inl (FinitePlace.equivHeightOneSpectrum v.1))]
      refine Finset.prod_congr rfl fun u hu ↦ ?_
      rw [hLG_fin v.1 v.2 u hu]
      have hmap : Matrix.of (fun i j ↦ σFin v.1 u (ι (bFin v.1 v.2 i j))) =
          ((σFin v.1 u).toRingHom.comp ι.toRingHom).mapMatrix (Matrix.of (bFin v.1 v.2)) := by
        ext i j; simp
      rw [hmap, ← RingHom.map_det]
      exact hσFin v.1 v.2 u hu _
  have hineq_G :
      (∏ u ∈ S_G, ∏ i : Fin n, normAbs u (L_G u i ⬝ᵥ x_G) / ⨆ j : Fin n, normAbs u (x_G j)) <
        deltaL (fun u ↦ Matrix.of (L_G u)) *
          twistedHeight (coordForms G n) 0 1 x_G ^ (-(n : ℝ) - ε) := by
    have hlhsE_nn : 0 ≤ lhsInf * lhsFin := mul_nonneg
      (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (Finset.prod_nonneg fun _ _ ↦
        div_nonneg (apply_nonneg _ _) (Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)) _)
      (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        div_nonneg (apply_nonneg _ _) (Real.iSup_nonneg fun _ ↦ apply_nonneg _ _))
    have hdetE_nn : 0 ≤ detInf * detFin := mul_nonneg
      (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (apply_nonneg _ _) _)
      (Finset.prod_nonneg fun _ _ ↦ apply_nonneg _ _)
    have hpow_lt := Real.rpow_lt_rpow hlhsE_nn hineq_E
      (inv_pos.mpr (Nat.cast_pos.mpr (Module.finrank_pos (R := ℚ) (M := K))))
    rw [Real.mul_rpow hdetE_nn (Real.rpow_nonneg p.mulHeight_pos.le _),
      ← Real.rpow_mul p.mulHeight_pos.le, mul_comm (-(n : ℝ) - ε),
      Real.rpow_mul p.mulHeight_pos.le, ← Projectivization.absMulHeight_def, ← hQ_eq,
      ← hlhs_G_eq, ← hdet_G_eq] at hpow_lt
    exact hpow_lt
  obtain ⟨ψ, hψ_mem, hψ_zero⟩ := hℋG_cov x_G hxG_ne (by rwa [hQ_eq]) hineq_G
  refine ⟨desc ψ, Finset.mem_image_of_mem desc hψ_mem, ?_⟩
  rw [Projectivization.memHyperplane_iff]
  exact (hdesc ψ (hℋG_ne ψ hψ_mem)).2 x hψ_zero

end GaloisLiftDescent

end NumberField
