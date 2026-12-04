module

public import PaperLib.Combinatorics.MatroidHodge.FanKahler
public import PaperLib.Combinatorics.MatroidHodge.ChowHodge

/-!
# Mixed Hodge–Riemann Relations & Lorentzian Nef Pairs on Kähler Fans

This module proves the mixed degree-`1` Hard Lefschetz and Hodge–Riemann relations on any balanced
simplicial fan satisfying `SimplicialFan.FullKahler`, and deduces that every pair of nef divisor
classes `(δ, γ)` forms a `GradedAlgebra.IsLorentzianNefPair`:

1. `SimplicialFan.balancedDeg_prod_nef_nonneg` and `SimplicialFan.balancedDeg_prod_ample_pos`:
   nonnegativity (resp. strict positivity) of top-degree products of nef (resp. ample) classes.
2. `SimplicialFan.mixedMultiBilin_nondegenerate_and_sigPos`: for `S.FullKahler hbal` of dimension
   `m + 2` and any `m` ample classes `h : Fin m → S.piece 1`, the mixed degree-`1` bilinear form
   `(x, y) ↦ deg((∏ i, h i) * x * y)` is nondegenerate and has positive inertia index `sigPos = 1`.
3. `SimplicialFan.FullKahler.isLorentzianNefPair`: for any `S.FullKahler hbal` and any two nef
   classes `δ, γ : S.piece 1`,
   `GradedAlgebra.IsLorentzianNefPair S.piece S.dim (S.balancedDeg hbal) δ.2 γ.2`.
-/

@[expose] public section

open BigOperators Finset GradedAlgebra

namespace SimplicialFan

section NefAmplePositivity

/-- Helper: product of `m` degree-`1` elements lies in `S.piece m`. -/
lemma prod_fin_mem_piece {V : Type} [Fintype V] [DecidableEq V] (S : SimplicialFan V)
    {m : ℕ} (h : Fin m → S.piece 1) :
    (∏ i : Fin m, (h i).1) ∈ S.piece m := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact SetLike.GradedOne.one_mem
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    exact SetLike.GradedMul.mul_mem (ih fun i ↦ h i.castSucc) (h (Fin.last k)).2

/-- Top-degree product of `S.dim` nef divisor classes on any balanced fan is nonnegative. -/
theorem balancedDeg_prod_nef_nonneg {V : Type} [Fintype V] [DecidableEq V]
    {S : SimplicialFan V} (hbal : S.IsBalanced)
    (h : Fin S.dim → S.piece 1) (hh : ∀ i, S.IsNef (h i)) :
    0 ≤ S.balancedDeg hbal ⟨∏ i : Fin S.dim, (h i).1, S.prod_fin_mem_piece h⟩ := by
  suffices haux : ∀ n {W : Type} [Fintype W] [DecidableEq W]
      {T : SimplicialFan W} (hT : T.IsBalanced) (hd : T.dim = n)
      (f : Fin n → T.piece 1) (_hf : ∀ i, T.IsNef (f i)),
      0 ≤ T.balancedDeg hT ⟨∏ i : Fin n, (f i).1, hd.symm ▸ T.prod_fin_mem_piece f⟩ from
    haux S.dim hbal rfl h hh
  intro n
  induction n with
  | zero =>
    intro W _ _ T hT hd f _
    have h1 : T.balancedDeg hT ⟨∏ i : Fin 0, (f i).1, hd.symm ▸ T.prod_fin_mem_piece f⟩ = 1 := by
      have hc := T.balancedDeg_coneMonomial hT T.empty_mem (by simp [hd])
      convert hc using 2; apply Subtype.ext; simp [coneMonomial_def]
    linarith
  | succ m ih =>
    intro W _ _ T hT hd f hf
    obtain ⟨c, hc_eq, hc_nn⟩ := (hf (Fin.last m)).exists_nonneg_rayClass_sum
    let p : T.ChowRing := ∏ i : Fin m, (f i.castSucc).1
    have hp : p ∈ T.piece (T.dim - 1) := by
      rw [hd]; exact T.prod_fin_mem_piece fun i ↦ f i.castSucc
    have hsub : (⟨∏ i : Fin (m + 1), (f i).1, hd.symm ▸ T.prod_fin_mem_piece f⟩ : T.piece T.dim) =
        ∑ v : W, c v • ⟨T.rayClass v * p, by
          have h1 := SetLike.GradedMul.mul_mem (T.rayClass_mem_one v) hp
          rwa [Nat.add_sub_of_le (by omega)] at h1⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      change ∏ i : Fin (m + 1), (f i).1 = _
      rw [Fin.prod_univ_castSucc, mul_comm, hc_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ by simp only [SetLike.val_smul, smul_mul_assoc, p]
    rw [hsub, map_sum]
    refine Finset.sum_nonneg fun v _ ↦ ?_
    rw [map_smul, smul_eq_mul, T.balancedDeg_rayClass_mul hT v ⟨p, hp⟩]
    refine mul_nonneg (hc_nn v) ?_
    have hih := ih (hT.star v) (show (T.star v).dim = m by simp [hd])
      (fun i ↦ T.starPullPiece v 1 (f i.castSucc)) (fun i ↦ (hf i.castSucc).starPull v)
    convert hih using 2
    apply Subtype.ext
    simp only [p, map_prod]; rfl

/-- Top-degree product of `S.dim` ample divisor classes on any balanced fan is strictly positive. -/
theorem balancedDeg_prod_ample_pos {V : Type} [Fintype V] [DecidableEq V]
    {S : SimplicialFan V} (hbal : S.IsBalanced)
    (h : Fin S.dim → S.piece 1) (hh : ∀ i, S.IsAmple (h i)) :
    0 < S.balancedDeg hbal ⟨∏ i : Fin S.dim, (h i).1, S.prod_fin_mem_piece h⟩ := by
  suffices haux : ∀ n {W : Type} [Fintype W] [DecidableEq W]
      {T : SimplicialFan W} (hT : T.IsBalanced) (hd : T.dim = n)
      (f : Fin n → T.piece 1) (_hf : ∀ i, T.IsAmple (f i)),
      0 < T.balancedDeg hT ⟨∏ i : Fin n, (f i).1, hd.symm ▸ T.prod_fin_mem_piece f⟩ from
    haux S.dim hbal rfl h hh
  intro n
  induction n with
  | zero =>
    intro W _ _ T hT hd f _
    have h1 : T.balancedDeg hT ⟨∏ i : Fin 0, (f i).1, hd.symm ▸ T.prod_fin_mem_piece f⟩ = 1 := by
      have hc := T.balancedDeg_coneMonomial hT T.empty_mem (by simp [hd])
      convert hc using 2; apply Subtype.ext; simp [coneMonomial_def]
    linarith
  | succ m ih =>
    intro W _ _ T hT hd f hf
    obtain ⟨σ, _, _, hcσ⟩ := T.pure T.empty_mem
    obtain ⟨v₀, _⟩ := Finset.card_pos.mp (show 0 < σ.card by omega)
    obtain ⟨c, hc_eq, hc_pos⟩ := (hf (Fin.last m)).exists_pos_rayClass_sum
    let p : T.ChowRing := ∏ i : Fin m, (f i.castSucc).1
    have hp : p ∈ T.piece (T.dim - 1) := by
      rw [hd]; exact T.prod_fin_mem_piece fun i ↦ f i.castSucc
    have hsub : (⟨∏ i : Fin (m + 1), (f i).1, hd.symm ▸ T.prod_fin_mem_piece f⟩ : T.piece T.dim) =
        ∑ v : W, c v • ⟨T.rayClass v * p, by
          have h1 := SetLike.GradedMul.mul_mem (T.rayClass_mem_one v) hp
          rwa [Nat.add_sub_of_le (by omega)] at h1⟩ := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      change ∏ i : Fin (m + 1), (f i).1 = _
      rw [Fin.prod_univ_castSucc, mul_comm, hc_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ by simp only [SetLike.val_smul, smul_mul_assoc, p]
    rw [hsub, map_sum]
    refine Finset.sum_pos (fun v _ ↦ ?_) ⟨v₀, Finset.mem_univ v₀⟩
    rw [map_smul, smul_eq_mul, T.balancedDeg_rayClass_mul hT v ⟨p, hp⟩]
    refine mul_pos (hc_pos v) ?_
    have hih := ih (hT.star v) (show (T.star v).dim = m by simp [hd])
      (fun i ↦ T.starPullPiece v 1 (f i.castSucc)) (fun i ↦ (hf i.castSucc).starPull v)
    convert hih using 2
    apply Subtype.ext
    simp only [p, map_prod]; rfl

end NefAmplePositivity

/-! ### 2. Mixed Degree-`1` Hard Lefschetz and Hodge–Riemann Relations -/

section MixedHR

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Multilinear mixed degree-`1` bilinear form
`B_h(x, y) = deg((∏ i, h i) * x * y)` on `S.piece 1` for `m + 2 = S.dim`. -/
noncomputable def mixedMultiBilin (S : SimplicialFan V) (hbal : S.IsBalanced)
    {m : ℕ} (hm : m + 2 = S.dim) (h : Fin m → S.piece 1) :
    LinearMap.BilinForm ℝ (S.piece 1) :=
  LinearMap.mk₂ ℝ
    (fun x y ↦ S.balancedDeg hbal
      ⟨(∏ i : Fin m, (h i).1) * (x.1 * y.1),
        hm ▸ SetLike.GradedMul.mul_mem (S.prod_fin_mem_piece h)
          (SetLike.GradedMul.mul_mem x.2 y.2)⟩)
    (fun x₁ x₂ y ↦ by
      rw [← map_add]; congr 1; apply Subtype.ext; simp only [Submodule.coe_add]; ring)
    (fun r x y ↦ by
      rw [← map_smul]; congr 1; apply Subtype.ext
      change (∏ i : Fin m, (h i).1) * ((r • x.1) * y.1) =
        r • ((∏ i : Fin m, (h i).1) * (x.1 * y.1))
      rw [smul_mul_assoc, mul_smul_comm])
    (fun x y₁ y₂ ↦ by
      rw [← map_add]; congr 1; apply Subtype.ext; simp only [Submodule.coe_add]; ring)
    (fun r x y ↦ by
      rw [← map_smul]; congr 1; apply Subtype.ext
      change (∏ i : Fin m, (h i).1) * (x.1 * (r • y.1)) =
        r • ((∏ i : Fin m, (h i).1) * (x.1 * y.1))
      rw [mul_smul_comm, mul_smul_comm])

@[simp] lemma mixedMultiBilin_apply (S : SimplicialFan V) (hbal : S.IsBalanced)
    {m : ℕ} (hm : m + 2 = S.dim) (h : Fin m → S.piece 1) (x y : S.piece 1) :
    mixedMultiBilin S hbal hm h x y = S.balancedDeg hbal
      ⟨(∏ i : Fin m, (h i).1) * (x.1 * y.1),
        hm ▸ SetLike.GradedMul.mul_mem (S.prod_fin_mem_piece h)
          (SetLike.GradedMul.mul_mem x.2 y.2)⟩ := rfl

lemma isSymm_mixedMultiBilin (S : SimplicialFan V) (hbal : S.IsBalanced)
    {m : ℕ} (hm : m + 2 = S.dim) (h : Fin m → S.piece 1) :
    (mixedMultiBilin S hbal hm h).IsSymm :=
  ⟨fun x y ↦ by simp only [mixedMultiBilin_apply, mul_comm x.1 y.1]⟩

/-- Elementary signature-`1` negative definiteness on the orthogonal complement of a positive
vector: if `B` is symmetric, nondegenerate, `sigPos B ≤ 1`, and `B e e > 0`, then on
`{z | B e z = 0}` we have `B z z ≤ 0`, with equality only for `z = 0`. -/
private lemma neg_def_on_ortho_of_sigPos_le_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (B : LinearMap.BilinForm ℝ E) (hB : B.IsSymm)
    (hnd : B.toQuadraticMap.Nondegenerate) (hsig : sigPos B.toQuadraticMap ≤ 1)
    {e : E} (he : 0 < B e e) {z : E} (hez : B e z = 0) :
    B z z ≤ 0 ∧ (B z z = 0 → z = 0) := by
  have hle : ∀ u : E, B e u = 0 → B u u ≤ 0 := fun u heu ↦ by
    have hcs := LinearMap.BilinForm.mul_self_le_sq_of_sigPos_le_one B hB hsig he.le (y := u)
    rw [heu] at hcs
    nlinarith
  refine ⟨hle z hez, fun hzz ↦ ?_⟩
  by_contra hzne
  have hex : ∃ w : E, B z w ≠ 0 := by
    by_contra hall
    push Not at hall
    let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, Submodule.eq_bot_iff] at hnd
    refine hzne (hnd z (QuadraticMap.mem_radical_iff'.mpr ⟨hall z, fun w ↦ ?_⟩))
    change B (z + w) (z + w) = B w w
    have hwz : B w z = 0 := (hB.eq w z).trans (hall w)
    simp only [map_add, LinearMap.add_apply, hall z, hall w, hwz, add_zero, zero_add]
  obtain ⟨w, hzw⟩ := hex
  let w' : E := w - (B e w / B e e) • e
  have hew' : B e w' = 0 := by
    simp only [w', map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (ne_of_gt he), sub_self]
  have hzw' : B z w' = B z w := by
    have hze : B z e = 0 := (hB.eq z e).trans hez
    simp [w', hze]
  have hzw'_ne : B z w' ≠ 0 := by rwa [hzw']
  let t : ℝ := (1 - B w' w') / (2 * B z w')
  let u : E := t • z + w'
  have heu : B e u = 0 := by simp [u, hez, hew']
  have huu_le : B u u ≤ 0 := hle u heu
  have huu_eq : B u u = 1 := by
    have hw'z : B w' z = B z w' := hB.eq w' z
    have hexp : B u u = t * t * B z z + 2 * t * B z w' + B w' w' := by
      simp only [u, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        hw'z]
      ring
    rw [hexp, hzz, mul_zero, zero_add]
    have h2ne : 2 * B z w' ≠ 0 := mul_ne_zero two_ne_zero hzw'_ne
    have hmul : 2 * t * B z w' = t * (2 * B z w') := by ring
    rw [hmul, show t * (2 * B z w') = 1 - B w' w' from div_mul_cancel₀ _ h2ne]
    ring
  linarith

/-- Continuity of a finite sum of continuous real-valued functions. -/
private lemma continuous_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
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

/-- Continuity of `t ↦ φ ((∏ i : Fin m, ((1 - t) • a i + t • b i)) * z)` for any linear
functional `φ : A →ₗ[ℝ] ℝ`. -/
private lemma continuous_linearMap_prod_affine {A : Type*} [CommRing A] [Algebra ℝ A]
    (φ : A →ₗ[ℝ] ℝ) {m : ℕ} (a b : Fin m → A) (z : A) :
    Continuous (fun t : ℝ ↦ φ ((∏ i : Fin m, ((1 - t) • a i + t • b i)) * z)) := by
  suffices h : ∀ (k : ℕ) (u v : Fin k → A),
      ∃ (N : ℕ) (c : ℕ → A), ∀ t : ℝ,
        ∏ i : Fin k, ((1 - t) • u i + t • v i) = ∑ j ∈ Finset.range N, t ^ j • c j by
    obtain ⟨N, c, hc⟩ := h m a b
    have hEq : (fun t : ℝ ↦ φ ((∏ i : Fin m, ((1 - t) • a i + t • b i)) * z)) =
        fun t ↦ ∑ j ∈ Finset.range N, t ^ j * φ (c j * z) := by
      ext t
      rw [hc t, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_mul_assoc, map_smul, smul_eq_mul]
    rw [hEq]
    exact continuous_sum_real _ _ fun j _ ↦ (continuous_id.pow j).mul continuous_const
  intro k
  induction k with
  | zero =>
    intro _ _
    exact ⟨1, fun _ ↦ 1, fun _ ↦ by simp⟩
  | succ r ih =>
    intro u v
    obtain ⟨N, c, hc⟩ := ih (fun i ↦ u i.castSucc) (fun i ↦ v i.castSucc)
    let p : A := u (Fin.last r)
    let q : A := v (Fin.last r) - u (Fin.last r)
    refine ⟨N + 1, fun j ↦
        (if j < N then c j * p else 0) + (if 1 ≤ j then c (j - 1) * q else 0), fun t ↦ ?_⟩
    rw [Fin.prod_univ_castSucc, hc t]
    have hlin : (1 - t) • u (Fin.last r) + t • v (Fin.last r) = p + t • q := by
      simp only [p, q, sub_smul, one_smul, smul_sub]; abel
    rw [hlin, mul_add, Finset.sum_mul, Finset.sum_mul]
    have h1 : (∑ j ∈ Finset.range N, t ^ j • c j * p) =
        ∑ j ∈ Finset.range (N + 1), t ^ j • (if j < N then c j * p else 0) := by
      rw [Finset.sum_range_succ]
      simp only [lt_self_iff_false, ↓reduceIte, smul_zero, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      simp [hj]
    have h2 : (∑ j ∈ Finset.range N, t ^ j • c j * (t • q)) =
        ∑ j ∈ Finset.range (N + 1), t ^ j • (if 1 ≤ j then c (j - 1) * q else 0) := by
      rw [Finset.sum_range_succ']
      simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, smul_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Nat.succ_sub_one, le_add_iff_nonneg_left, zero_le, ↓reduceIte, pow_succ]
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (t ^ j) t]
    rw [h1, h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (smul_add _ _ _).symm

/-- **Mixed Degree-`1` Hard Lefschetz & Hodge–Riemann**:
If `S` satisfies `FullKahler` with `S.dim = m + 2` and `h : Fin m → S.piece 1` are ample classes,
then `mixedMultiBilin S hbal hm h` is nondegenerate and has positive inertia index `sigPos = 1`. -/
theorem mixedMultiBilin_nondegenerate_and_sigPos :
    ∀ (m : ℕ) {W : Type} [Fintype W] [DecidableEq W] {S : SimplicialFan W} (hbal : S.IsBalanced)
      (hm : m + 2 = S.dim) (_hFK : S.FullKahler hbal)
      (h : Fin m → S.piece 1) (_hh : ∀ i, S.IsAmple (h i)),
      (mixedMultiBilin S hbal hm h).toQuadraticMap.Nondegenerate ∧
      sigPos (mixedMultiBilin S hbal hm h).toQuadraticMap = 1 := by
  intro m
  induction m with
  | zero =>
    intro W _ _ S hbal hm hFK h _
    have hnd : (mixedMultiBilin S hbal hm h).toQuadraticMap.Nondegenerate := by
      let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
      rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      have hB0 : ∀ y : S.piece 1, mixedMultiBilin S hbal hm h x y = 0 := fun y ↦ by
        have h0 : mixedMultiBilin S hbal hm h x x = 0 := (QuadraticMap.mem_radical_iff'.mp hx).1
        have h1 : mixedMultiBilin S hbal hm h (x + y) (x + y) =
            mixedMultiBilin S hbal hm h y y := (QuadraticMap.mem_radical_iff'.mp hx).2 y
        have hsym := (isSymm_mixedMultiBilin S hbal hm h).eq y x
        simp only [map_add, LinearMap.add_apply] at h1
        linarith
      have h0 : poincarePairing S.piece S.dim (S.balancedDeg hbal) 1 (by omega) x = 0 := by
        ext y
        have hy2 : y.1 ∈ S.piece 1 :=
          Eq.mp (congrArg (fun n ↦ y.1 ∈ S.piece n) (by omega)) y.2
        have hy := hB0 ⟨y.1, hy2⟩
        simp only [mixedMultiBilin_apply, Finset.univ_eq_empty, Finset.prod_empty, one_mul] at hy
        simpa [poincarePairing_apply] using hy
      exact (hFK.poincare 1 (by omega)).1 (h0.trans (map_zero _).symm)
    obtain ⟨ℓ, hℓ⟩ := hFK.exists_isAmple
    have hEq : mixedMultiBilin S hbal hm h =
        lefschetzBilin S.piece S.dim (S.balancedDeg hbal) ℓ.2 1 (by omega) := by
      ext x y
      simp only [mixedMultiBilin_apply, lefschetzBilin_apply, Finset.univ_eq_empty,
        Finset.prod_empty, show S.dim - 2 * 1 = 0 by omega, pow_zero]
    have _ : Nontrivial S.ChowRing := nontrivial_chowRing_of_isBalanced hbal
    have hsig : sigPos (mixedMultiBilin S hbal hm h).toQuadraticMap = 1 := by
      rw [hEq]
      exact sigPos_lefschetzBilin_one_eq_one S.piece S.dim S.piece_zero_eq_span_one
        (S.piece_eq_bot_of_gt (Nat.lt_succ_self S.dim)) (by omega) (hFK.kahler hℓ)
    exact ⟨hnd, hsig⟩
  | succ k ih =>
    intro W _ _ S hbal hm hFK
    -- First prove nondegeneracy for ANY `(k + 1)`-tuple of ample classes on `S`.
    have hnd_all : ∀ (f : Fin (k + 1) → S.piece 1), (∀ i, S.IsAmple (f i)) →
        (mixedMultiBilin S hbal hm f).toQuadraticMap.Nondegenerate := by
      intro f hf
      let _ : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
      rw [QuadraticMap.nondegenerate_iff_radical_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      have hB0 : ∀ y : S.piece 1, mixedMultiBilin S hbal hm f x y = 0 := fun y ↦ by
        have h0 : mixedMultiBilin S hbal hm f x x = 0 := (QuadraticMap.mem_radical_iff'.mp hx).1
        have h1 : mixedMultiBilin S hbal hm f (x + y) (x + y) =
            mixedMultiBilin S hbal hm f y y := (QuadraticMap.mem_radical_iff'.mp hx).2 y
        have hsym := (isSymm_mixedMultiBilin S hbal hm f).eq y x
        simp only [map_add, LinearMap.add_apply] at h1
        linarith
      -- By Poincaré duality in degree `S.dim - 1`, `(∏ i, f i) * x = 0`.
      have hprod_mem : (∏ i : Fin (k + 1), (f i).1) * x.1 ∈ S.piece (S.dim - 1) := by
        have h1 := SetLike.GradedMul.mul_mem (S.prod_fin_mem_piece f) x.2
        rwa [show k + 1 + 1 = S.dim - 1 by omega] at h1
      have hprod_zero : (∏ i : Fin (k + 1), (f i).1) * x.1 = 0 := by
        have hp0 : poincarePairing S.piece S.dim (S.balancedDeg hbal) (S.dim - 1) (by omega)
            ⟨(∏ i : Fin (k + 1), (f i).1) * x.1, hprod_mem⟩ = 0 := by
          ext y
          have hy2 : y.1 ∈ S.piece 1 :=
            Eq.mp (congrArg (fun n ↦ y.1 ∈ S.piece n) (by omega)) y.2
          have hy := hB0 ⟨y.1, hy2⟩
          simp only [poincarePairing_apply, LinearMap.zero_apply]
          simp only [mixedMultiBilin_apply] at hy
          rw [← hy]; congr 1; apply Subtype.ext; ring
        have hsub := (hFK.poincare (S.dim - 1) (by omega)).1 (hp0.trans (map_zero _).symm)
        exact congrArg Subtype.val hsub
      -- Restrict to every star `S.star v`.
      let flast : S.piece 1 := f (Fin.last k)
      let finit : Fin k → S.piece 1 := fun i ↦ f i.castSucc
      have hstar_neg : ∀ v : W,
          let Bv := mixedMultiBilin (S.star v) (hbal.star v) (by simp; omega)
            (fun i ↦ S.starPullPiece v 1 (finit i))
          let xv := S.starPullPiece v 1 x
          Bv xv xv ≤ 0 ∧ (Bv xv xv = 0 → xv = 0) := by
        intro v
        let Bv := mixedMultiBilin (S.star v) (hbal.star v) (by simp; omega)
          (fun i ↦ S.starPullPiece v 1 (finit i))
        let hv := S.starPullPiece v 1 flast
        let xv := S.starPullPiece v 1 x
        obtain ⟨hndv, hsigv⟩ := ih (hbal.star v) (by simp; omega) (hFK.star v)
          (fun i ↦ S.starPullPiece v 1 (finit i)) (fun i ↦ (hf i.castSucc).starPull v)
        have hpos_v : 0 < Bv hv hv := by
          let g : Fin (S.star v).dim → (S.star v).piece 1 := fun j ↦
            if hj : j.1 < k then S.starPullPiece v 1 (finit ⟨j.1, hj⟩) else hv
          have hg_amp : ∀ j, (S.star v).IsAmple (g j) := fun j ↦ by
            dsimp [g]; split_ifs with hj
            · exact (hf _).starPull v
            · exact (hf _).starPull v
          have hpos := balancedDeg_prod_ample_pos (hbal.star v) g hg_amp
          have hprod_eq : (∏ j : Fin (S.star v).dim, (g j).1) =
              (∏ i : Fin k, (S.starPullPiece v 1 (finit i)).1) * (hv.1 * hv.1) := by
            have hd' : (S.star v).dim = k + 2 := by simp; omega
            have h1 : ∀ (n : ℕ) (hn : n = k + 2) (F : Fin n → (S.star v).ChowRing)
                (hF1 : ∀ (j : Fin n) (hj : j.1 < k),
                  F j = (S.starPullPiece v 1 (finit ⟨j.1, hj⟩)).1)
                (hF2 : ∀ (j : Fin n), ¬(j.1 < k) → F j = hv.1),
                ∏ j : Fin n, F j =
                  (∏ i : Fin k, (S.starPullPiece v 1 (finit i)).1) * (hv.1 * hv.1) := by
              intro n hn F hF1 hF2
              subst hn
              rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc,
                hF2 (Fin.last (k + 1)) (by simp), hF2 (Fin.last k).castSucc (by simp), mul_assoc]
              congr 1
              refine Finset.prod_congr rfl fun i _ ↦ ?_
              exact hF1 i.castSucc.castSucc i.2
            exact h1 (S.star v).dim hd' (fun j ↦ (g j).1)
              (fun j hj ↦ by simp [g, hj]) (fun j hj ↦ by simp [g, hj])
          rw [mixedMultiBilin_apply]
          convert hpos using 2
          exact Subtype.ext hprod_eq.symm
        have hortho_v : Bv hv xv = 0 := by
          rw [mixedMultiBilin_apply]
          have h0 : (∏ i : Fin k, (S.starPullPiece v 1 (finit i)).1) * (hv.1 * xv.1) = 0 := by
            have hpull : S.starPull v ((∏ i : Fin (k + 1), (f i).1) * x.1) = 0 := by
              rw [hprod_zero, map_zero]
            rw [Fin.prod_univ_castSucc, map_mul, map_mul, map_prod] at hpull
            simpa [hv, xv, finit, flast, mul_assoc] using hpull
          rw [show (⟨(∏ i : Fin k, (S.starPullPiece v 1 (finit i)).1) * (hv.1 * xv.1), _⟩ :
              (S.star v).piece (S.star v).dim) = 0 from Subtype.ext h0, map_zero]
        exact neg_def_on_ortho_of_sigPos_le_one Bv (isSymm_mixedMultiBilin _ _ _ _) hndv hsigv.le
          hpos_v hortho_v
      -- Sum over `v` using `flast = ∑ c v • rayClass v` (`c v > 0`).
      obtain ⟨c, hc_eq, hc_pos⟩ := (hf (Fin.last k)).exists_pos_rayClass_sum
      have hrem_mem : (∏ i : Fin k, (finit i).1) * (x.1 * x.1) ∈ S.piece (S.dim - 1) := by
        have h1 := SetLike.GradedMul.mul_mem (S.prod_fin_mem_piece finit)
          (SetLike.GradedMul.mul_mem x.2 x.2)
        rwa [show k + (1 + 1) = S.dim - 1 by omega] at h1
      have hsum0 : ∑ v : W, c v *
          mixedMultiBilin (S.star v) (hbal.star v) (by simp; omega)
            (fun i ↦ S.starPullPiece v 1 (finit i))
            (S.starPullPiece v 1 x) (S.starPullPiece v 1 x) = 0 := by
        have hL := hB0 x
        rw [mixedMultiBilin_apply] at hL
        have hsub : (⟨(∏ i : Fin (k + 1), (f i).1) * (x.1 * x.1),
              hm ▸ SetLike.GradedMul.mul_mem (S.prod_fin_mem_piece f)
                (SetLike.GradedMul.mul_mem x.2 x.2)⟩ : S.piece S.dim) =
            ∑ v : W, c v • ⟨S.rayClass v * ((∏ i : Fin k, (finit i).1) * (x.1 * x.1)), by
              have h1 := SetLike.GradedMul.mul_mem (S.rayClass_mem_one v) hrem_mem
              rwa [Nat.add_sub_of_le (by omega)] at h1⟩ := by
          apply Subtype.ext
          rw [Submodule.coe_sum]
          change (∏ i : Fin (k + 1), (f i).1) * (x.1 * x.1) = _
          rw [Fin.prod_univ_castSucc, mul_assoc,
            mul_comm (f (Fin.last k)).1 (x.1 * x.1), ← mul_assoc,
            mul_comm ((∏ i : Fin k, (finit i).1) * (x.1 * x.1)) (f (Fin.last k)).1,
            hc_eq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ ↦ by simp only [SetLike.val_smul, smul_mul_assoc]
        rw [hsub, map_sum] at hL
        rw [← hL]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [map_smul, smul_eq_mul, S.balancedDeg_rayClass_mul hbal v ⟨_, hrem_mem⟩]
        congr 1; simp only [mixedMultiBilin_apply]
        congr 1; apply Subtype.ext
        simp only [map_mul, map_prod]; rfl
      have hstar_zero : ∀ v : W, S.starPull v x.1 = 0 := fun v ↦ by
        have hnn : ∀ w : W, 0 ≤ -(c w *
            mixedMultiBilin (S.star w) (hbal.star w) (by simp; omega)
              (fun i ↦ S.starPullPiece w 1 (finit i))
              (S.starPullPiece w 1 x) (S.starPullPiece w 1 x)) := fun w ↦ by
          have := (hstar_neg w).1
          nlinarith [hc_pos w]
        have hneg_sum : ∑ w : W, -(c w *
            mixedMultiBilin (S.star w) (hbal.star w) (by simp; omega)
              (fun i ↦ S.starPullPiece w 1 (finit i))
              (S.starPullPiece w 1 x) (S.starPullPiece w 1 x)) = 0 := by
          rw [Finset.sum_neg_distrib, hsum0, neg_zero]
        have hv0 := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ ↦ hnn w)).mp hneg_sum v
          (Finset.mem_univ v)
        have hBv0 : mixedMultiBilin (S.star v) (hbal.star v) (by simp; omega)
            (fun i ↦ S.starPullPiece v 1 (finit i))
            (S.starPullPiece v 1 x) (S.starPullPiece v 1 x) = 0 := by
          have h1 : c v * mixedMultiBilin (S.star v) (hbal.star v) (by simp; omega)
              (fun i ↦ S.starPullPiece v 1 (finit i))
              (S.starPullPiece v 1 x) (S.starPullPiece v 1 x) = 0 := by linarith
          exact (mul_eq_zero.mp h1).resolve_left (ne_of_gt (hc_pos v))
        exact congrArg Subtype.val ((hstar_neg v).2 hBv0)
      exact eq_zero_of_starPull_eq_zero hbal hFK.poincare (by omega) hstar_zero
    -- Now prove both nondegeneracy and `sigPos = 1` by homotopy to `(ℓ, ..., ℓ)`.
    intro h hh
    refine ⟨hnd_all h hh, ?_⟩
    obtain ⟨ℓ, hℓ⟩ := hFK.exists_isAmple
    let ht : ℝ → Fin (k + 1) → S.piece 1 := fun t i ↦ (1 - t) • ℓ + t • h i
    let Bt : ℝ → LinearMap.BilinForm ℝ (S.piece 1) := fun t ↦
      mixedMultiBilin S hbal hm (ht t)
    obtain ⟨Wc, hWc⟩ := Submodule.exists_isCompl (S.piece S.dim)
    let φ : S.ChowRing →ₗ[ℝ] ℝ :=
      (S.balancedDeg hbal).comp (Submodule.projectionOnto (S.piece S.dim) Wc hWc)
    have hφ_eq : ∀ z : S.piece S.dim, φ z.1 = S.balancedDeg hbal z := fun z ↦ by
      simp only [φ, LinearMap.comp_apply]
      rw [Submodule.projectionOnto_apply_left hWc z]
    have hcont : ∀ x y : S.piece 1, ContinuousOn (fun t ↦ Bt t x y) (Set.Icc 0 1) := fun x y ↦ by
      have hEq : (fun t : ℝ ↦ Bt t x y) =
          fun t ↦ φ ((∏ i : Fin (k + 1), ((1 - t) • ℓ.1 + t • (h i).1)) * (x.1 * y.1)) := by
        ext t
        rw [show Bt t x y = S.balancedDeg hbal _ from rfl, ← hφ_eq]
        rfl
      rw [hEq]
      exact (continuous_linearMap_prod_affine φ (fun _ ↦ ℓ.1) (fun i ↦ (h i).1)
        (x.1 * y.1)).continuousOn
    have hnd : ∀ t ∈ Set.Icc (0 : ℝ) 1, (Bt t).toQuadraticMap.Nondegenerate := fun t hmem ↦ by
      refine hnd_all (ht t) fun i ↦ ?_
      by_cases ht0 : t = 0
      · subst ht0; simpa [ht] using hℓ
      · have ht_pos : 0 < t := lt_of_le_of_ne hmem.1 (Ne.symm ht0)
        have h1t_nn : 0 ≤ 1 - t := sub_nonneg.mpr hmem.2
        exact (hℓ.isNef.smul_of_nonneg h1t_nn).add_isAmple ((hh i).smul_of_pos ht_pos)
    have hconst := (sigPos_const_of_nondegenerate_Icc Bt hcont hnd 1 ⟨zero_le_one, le_rfl⟩
      0 ⟨le_rfl, zero_le_one⟩).1
    have hB1 : Bt 1 = mixedMultiBilin S hbal hm h := by
      ext x y; simp [Bt, ht]
    have hB0 : Bt 0 = lefschetzBilin S.piece S.dim (S.balancedDeg hbal) ℓ.2 1 (by omega) := by
      ext x y
      simp only [Bt, mixedMultiBilin_apply, lefschetzBilin_apply, ht]
      congr 1; apply Subtype.ext
      have hexp : S.dim - 2 * 1 = k + 1 := by omega
      simp [hexp]
    have _ : Nontrivial S.ChowRing := nontrivial_chowRing_of_isBalanced hbal
    rw [hB1, hB0] at hconst
    exact hconst.trans (sigPos_lefschetzBilin_one_eq_one S.piece S.dim S.piece_zero_eq_span_one
      (S.piece_eq_bot_of_gt (Nat.lt_succ_self S.dim)) (by omega) (hFK.kahler hℓ))

/-- **Lorentzian Nef Pairs on Kähler Fans**: on any balanced simplicial fan satisfying
`FullKahler`, every pair of nef classes `(δ, γ)` is a `GradedAlgebra.IsLorentzianNefPair`. -/
theorem FullKahler.isLorentzianNefPair {S : SimplicialFan V} {hbal : S.IsBalanced}
    (hFK : S.FullKahler hbal) {δ γ : S.piece 1} (hδ : S.IsNef δ) (hγ : S.IsNef γ) :
    GradedAlgebra.IsLorentzianNefPair S.piece S.dim (S.balancedDeg hbal) δ.2 γ.2 := by
  rw [isLorentzianNefPair_iff]
  constructor
  · intro k hk
    let f : Fin S.dim → S.piece 1 := fun i ↦ if i.1 < S.dim - k then δ else γ
    have hf : ∀ i, S.IsNef (f i) := fun i ↦ by
      dsimp [f]; split_ifs <;> assumption
    have hnn := balancedDeg_prod_nef_nonneg hbal f hf
    have hprod : (∏ i : Fin S.dim, (f i).1) = δ.1 ^ (S.dim - k) * γ.1 ^ k := by
      have hsplit : (Finset.univ : Finset (Fin S.dim)) =
          (Finset.univ.filter fun i : Fin S.dim ↦ i.1 < S.dim - k) ∪
          (Finset.univ.filter fun i : Fin S.dim ↦ ¬(i.1 < S.dim - k)) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        exact em _
      have hdisj : Disjoint
          (Finset.univ.filter fun i : Fin S.dim ↦ i.1 < S.dim - k)
          (Finset.univ.filter fun i : Fin S.dim ↦ ¬(i.1 < S.dim - k)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hcardL : (Finset.univ.filter (fun i : Fin S.dim ↦ i.1 < S.dim - k)).card =
          S.dim - k := by
        have heqv : (Finset.univ.filter (fun i : Fin S.dim ↦ i.1 < S.dim - k)) =
            (Finset.univ : Finset (Fin (S.dim - k))).map
              ⟨fun j ↦ ⟨j.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
        rw [heqv, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      rw [hsplit, Finset.prod_union hdisj]
      have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin S.dim ↦ i.1 < S.dim - k), (f i).1) =
          δ.1 ^ (S.dim - k) := by
        have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin S.dim ↦ i.1 < S.dim - k),
            (f i).1 = δ.1 := fun i hi ↦ by
          simp only [Finset.mem_filter] at hi; simp [f, hi.2]
        rw [Finset.prod_congr rfl hconst, Finset.prod_const, hcardL]
      have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin S.dim ↦ ¬(i.1 < S.dim - k)), (f i).1) =
          γ.1 ^ k := by
        have hconst : ∀ i ∈ Finset.univ.filter (fun i : Fin S.dim ↦ ¬(i.1 < S.dim - k)),
            (f i).1 = γ.1 := fun i hi ↦ by
          simp only [Finset.mem_filter] at hi; simp [f, hi.2]
        rw [Finset.prod_congr rfl hconst, Finset.prod_const]
        congr 1
        have hcard1 : (Finset.univ.filter (fun i : Fin S.dim ↦ i.1 < S.dim - k)).card +
            (Finset.univ.filter (fun i : Fin S.dim ↦ ¬(i.1 < S.dim - k))).card = S.dim := by
          rw [← Finset.card_union_of_disjoint hdisj, ← hsplit, Finset.card_univ, Fintype.card_fin]
        omega
      rw [h1, h2]
    rw [mixedIntersection_apply]
    convert hnn using 2
    exact Subtype.ext hprod.symm
  · intro t ht k hk
    obtain ⟨ℓ, hℓ⟩ := hFK.exists_isAmple
    let α : S.piece 1 := δ + t • γ
    have hα : S.IsNef α := hδ.add (hγ.smul_of_nonneg ht)
    let m : ℕ := S.dim - 2
    have hm : m + 2 = S.dim := by omega
    let hε : ℝ → Fin m → S.piece 1 := fun ε i ↦
      if i.1 < m - k then α + ε • ℓ else γ + ε • ℓ
    let Bε : ℝ → LinearMap.BilinForm ℝ (S.piece 1) := fun ε ↦
      mixedMultiBilin S hbal hm (hε ε)
    let B0 : LinearMap.BilinForm ℝ (S.piece 1) :=
      mixedWeightBilin S.piece S.dim (S.balancedDeg hbal) α.2 γ.2 k hk
    obtain ⟨Wc, hWc⟩ := Submodule.exists_isCompl (S.piece S.dim)
    let φ : S.ChowRing →ₗ[ℝ] ℝ :=
      (S.balancedDeg hbal).comp (Submodule.projectionOnto (S.piece S.dim) Wc hWc)
    have hφ_eq : ∀ z : S.piece S.dim, φ z.1 = S.balancedDeg hbal z := fun z ↦ by
      simp only [φ, LinearMap.comp_apply]
      rw [Submodule.projectionOnto_apply_left hWc z]
    have hB0_eq : B0 = Bε 0 := by
      ext x y
      simp only [B0, Bε, mixedWeightBilin_apply, mixedMultiBilin_apply]
      congr 1; apply Subtype.ext
      change α.1 ^ (m - k) * γ.1 ^ k * (x.1 * y.1) = (∏ i : Fin m, (hε 0 i).1) * (x.1 * y.1)
      congr 1
      have hsplit : (Finset.univ : Finset (Fin m)) =
          (Finset.univ.filter fun i : Fin m ↦ i.1 < m - k) ∪
          (Finset.univ.filter fun i : Fin m ↦ ¬(i.1 < m - k)) := by
        ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        exact em _
      have hdisj : Disjoint
          (Finset.univ.filter fun i : Fin m ↦ i.1 < m - k)
          (Finset.univ.filter fun i : Fin m ↦ ¬(i.1 < m - k)) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
      have hcardL : (Finset.univ.filter (fun i : Fin m ↦ i.1 < m - k)).card = m - k := by
        have heqv : (Finset.univ.filter (fun i : Fin m ↦ i.1 < m - k)) =
            (Finset.univ : Finset (Fin (m - k))).map
              ⟨fun j ↦ ⟨j.1, by omega⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
          exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩
        rw [heqv, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      rw [hsplit, Finset.prod_union hdisj]
      have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < m - k), (hε 0 i).1) =
          α.1 ^ (m - k) := by
        have hc : ∀ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < m - k), (hε 0 i).1 = α.1 :=
          fun i hi ↦ by simp only [Finset.mem_filter] at hi; simp [hε, hi.2]
        rw [Finset.prod_congr rfl hc, Finset.prod_const, hcardL]
      have h2 : (∏ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬(i.1 < m - k)), (hε 0 i).1) =
          γ.1 ^ k := by
        have hc : ∀ i ∈ Finset.univ.filter (fun i : Fin m ↦ ¬(i.1 < m - k)), (hε 0 i).1 = γ.1 :=
          fun i hi ↦ by simp only [Finset.mem_filter] at hi; simp [hε, hi.2]
        rw [Finset.prod_congr rfl hc, Finset.prod_const]
        have htot : (Finset.univ.filter (fun i : Fin m ↦ i.1 < m - k)).card +
            (Finset.univ.filter (fun i : Fin m ↦ ¬(i.1 < m - k))).card = m := by
          rw [← Finset.card_union_of_disjoint hdisj, ← hsplit, Finset.card_univ, Fintype.card_fin]
        congr 1; omega
      rw [h1, h2]
    have htend : ∀ x y : S.piece 1,
        Filter.Tendsto (fun ε ↦ Bε ε x y) (nhdsWithin 0 (Set.Ioi 0)) (nhds (B0 x y)) := by
      intro x y
      rw [hB0_eq]
      have hcont : Continuous (fun ε : ℝ ↦ Bε ε x y) := by
        let a : Fin m → S.ChowRing := fun i ↦ if i.1 < m - k then α.1 else γ.1
        let b : Fin m → S.ChowRing := fun i ↦ a i + ℓ.1
        have hEq : (fun ε : ℝ ↦ Bε ε x y) =
            fun ε ↦ φ ((∏ i : Fin m, ((1 - ε) • a i + ε • b i)) * (x.1 * y.1)) := by
          ext ε
          rw [show Bε ε x y = S.balancedDeg hbal _ from rfl, ← hφ_eq]
          change φ ((∏ i : Fin m, (hε ε i).1) * (x.1 * y.1)) = _
          congr 2
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hlin : (1 - ε) • a i + ε • (a i + ℓ.1) = a i + ε • ℓ.1 := by
            rw [sub_smul, one_smul, smul_add]; abel
          change (hε ε i).1 = (1 - ε) • a i + ε • (a i + ℓ.1)
          rw [hlin]
          dsimp [hε, a]; split_ifs <;> rfl
        rw [hEq]
        exact continuous_linearMap_prod_affine φ a b (x.1 * y.1)
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hle : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), sigPos (Bε ε).toQuadraticMap ≤ 1 := by
      filter_upwards [self_mem_nhdsWithin] with ε hε_pos
      have hamp : ∀ i : Fin m, S.IsAmple (hε ε i) := fun i ↦ by
        dsimp [hε]; split_ifs
        · exact hα.add_isAmple (hℓ.smul_of_pos hε_pos)
        · exact hγ.add_isAmple (hℓ.smul_of_pos hε_pos)
      exact (mixedMultiBilin_nondegenerate_and_sigPos m hbal hm hFK (hε ε) hamp).2.le
    exact sigPos_le_of_tendsto_le Bε B0 htend hle

end MixedHR

end SimplicialFan
