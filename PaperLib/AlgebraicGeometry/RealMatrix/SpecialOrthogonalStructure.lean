module

public import PaperLib.AlgebraicGeometry.RealMatrix.Orthogonal

/-!
# Zariski Connectedness and Absence of Compact Factors for `SO(p, q)` and `SO(Q_{μ,ν})`

This module proves that the standard indefinite special orthogonal group `SO(p, q)(ℝ)` and every
positive-weighted diagonal indefinite special orthogonal group `SO(Q_{μ,ν})(ℝ)` are Zariski
connected for all `p, q : ℕ`, and have no compact algebraic factors whenever `1 ≤ p`, `1 ≤ q`, and
`3 ≤ p + q`.

Zariski connectedness is established unconditionally for all `p, q : ℕ` by showing via column
reduction (inducting on `p` from the compact `SO(n)` base case) that `SO(p, q)(ℝ)` is generated
by rational Givens rotation curves in same-sign coordinate planes and rational hyperbolic boost
curves `ℝˣ → SO(p, q)(ℝ)` in mixed-sign coordinate planes, each of which is Zariski connected and
contains the identity. Absence of compact factors is deduced by mapping `SL(2, ℝ)` into every
signature `(2, 1)` and `(1, 2)` coordinate triple via the quadratic spin homomorphism
`SL(2, ℝ) → SO(2, 1)(ℝ)`, killing all same-sign Givens generators and positive-parameter boosts via
`hasNoCompactFactors_slTwoSubgroup`, and extending to all nonzero boost parameters by clearing
denominators. Scaling conjugacy transfers both properties to `SO(Q_{μ,ν})(ℝ)`.

## Main declarations

* `RealMatrix.isZariskiConnected_specialOrthogonalPQ`: Zariski connectedness of
  `glMatrixSet (specialOrthogonalPQ p q)` for all `p, q : ℕ`.
* `RealMatrix.hasNoCompactFactors_specialOrthogonalPQ`: absence of compact factors for
  `specialOrthogonalPQ p q` whenever `1 ≤ p`, `1 ≤ q`, and `3 ≤ p + q`.
* `RealMatrix.isZariskiConnected_specialOrthogonalIndefinite`: Zariski connectedness of
  `glMatrixSet (specialOrthogonalIndefinite μ ν)` for all strictly positive weights `μ`, `ν`.
* `RealMatrix.hasNoCompactFactors_specialOrthogonalIndefinite`: absence of compact factors for
  `specialOrthogonalIndefinite μ ν` whenever `1 ≤ p`, `1 ≤ q`, `3 ≤ p + q`, and `μ`, `ν` are
  strictly positive.
* `RealMatrix.not_hasNoCompactFactors_specialOrthogonalPQ_two_zero`: sharpness witness showing that
  compact `SO(2, 0)(ℝ)` fails `HasNoCompactFactors`.
-/

@[expose] public section

namespace RealMatrix

open Matrix MvPolynomial

/-! ## Generic Coordinate-Block Matrix Embeddings -/

section BlockEmbed

private noncomputable def embedMat {M N : ℕ} (k : Fin M → Fin N)
    (A : Matrix (Fin M) (Fin M) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun a b ↦
    if ha : ∃ i, k i = a then
      if hb : ∃ j, k j = b then A ha.choose hb.choose else 0
    else if a = b then 1 else 0

private lemma embedMat_apply_k {M N : ℕ} {k : Fin M → Fin N} (hk : Function.Injective k)
    (A : Matrix (Fin M) (Fin M) ℝ) (i j : Fin M) : embedMat k A (k i) (k j) = A i j := by
  have ha : ∃ r, k r = k i := ⟨i, rfl⟩
  have hb : ∃ s, k s = k j := ⟨j, rfl⟩
  simp only [embedMat, Matrix.of_apply, ha, hb, ↓reduceDIte]
  rw [hk ha.choose_spec, hk hb.choose_spec]

private lemma embedMat_apply_off {M N : ℕ} {k : Fin M → Fin N} (A : Matrix (Fin M) (Fin M) ℝ)
    {a b : Fin N} (h : (∀ i, k i ≠ a) ∨ (∀ j, k j ≠ b)) :
    embedMat k A a b = if a = b then 1 else 0 := by
  rcases h with ha | hb
  · simp [embedMat, show ¬ ∃ i, k i = a from fun ⟨i, hi⟩ ↦ ha i hi]
  · have hnb : ¬ ∃ j, k j = b := fun ⟨j, hj⟩ ↦ hb j hj
    by_cases ha : ∃ i, k i = a
    · obtain ⟨i, rfl⟩ := ha; simp [embedMat, hnb, hb i]
    · simp [embedMat, ha]

private lemma embedMat_one {M N : ℕ} {k : Fin M → Fin N} (hk : Function.Injective k) :
    embedMat k 1 = 1 := by
  ext a b; by_cases ha : ∃ i, k i = a
  · obtain ⟨i, rfl⟩ := ha; by_cases hb : ∃ j, k j = b
    · obtain ⟨j, rfl⟩ := hb; rw [embedMat_apply_k hk, Matrix.one_apply, Matrix.one_apply]
      by_cases hij : i = j <;> simp [hij, hk.eq_iff]
    · push Not at hb; rw [embedMat_apply_off _ (Or.inr hb), Matrix.one_apply]
  · push Not at ha; rw [embedMat_apply_off _ (Or.inl ha), Matrix.one_apply]

private lemma embedMat_transpose {M N : ℕ} {k : Fin M → Fin N} (hk : Function.Injective k)
    (A : Matrix (Fin M) (Fin M) ℝ) : (embedMat k A)ᵀ = embedMat k Aᵀ := by
  ext a b; rw [Matrix.transpose_apply]; by_cases ha : ∃ i, k i = a
  · obtain ⟨i, rfl⟩ := ha; by_cases hb : ∃ j, k j = b
    · obtain ⟨j, rfl⟩ := hb; rw [embedMat_apply_k hk, embedMat_apply_k hk]; rfl
    · push Not at hb
      rw [embedMat_apply_off _ (Or.inl hb), embedMat_apply_off _ (Or.inr hb)]; simp only [eq_comm]
  · push Not at ha
    rw [embedMat_apply_off _ (Or.inr ha), embedMat_apply_off _ (Or.inl ha)]; simp only [eq_comm]

private lemma embedMat_mul_diag_apply {M N : ℕ} {k : Fin M → Fin N} (hk : Function.Injective k)
    (w : Fin N → ℝ) (A B : Matrix (Fin M) (Fin M) ℝ) (a b : Fin N) :
    (embedMat k A * Matrix.diagonal w * embedMat k B) a b =
      if ha : ∃ i, k i = a then
        if hb : ∃ j, k j = b then (A * Matrix.diagonal (w ∘ k) * B) ha.choose hb.choose else 0
      else if a = b then w a else 0 := by
  classical
  rw [Matrix.mul_assoc, Matrix.mul_apply]; simp_rw [Matrix.diagonal_mul]
  by_cases ha : ∃ i, k i = a
  · obtain ⟨i, rfl⟩ := ha
    have hha : ∃ r, k r = k i := ⟨i, rfl⟩
    simp only [hha, ↓reduceDIte]; rw [hk hha.choose_spec]
    have hsum : ∑ x : Fin N, embedMat k A (k i) x * (w x * embedMat k B x b) =
        ∑ r : Fin M, A i r * (w (k r) * embedMat k B (k r) b) := by
      have hsub : ∑ x : Fin N, embedMat k A (k i) x * (w x * embedMat k B x b) =
          ∑ x ∈ Finset.univ.image k, embedMat k A (k i) x * (w x * embedMat k B x b) := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
        have hnx : ∀ r, k r ≠ x := fun r hr ↦ hx (Finset.mem_image.2 ⟨r, Finset.mem_univ r, hr⟩)
        rw [embedMat_apply_off A (Or.inr hnx)]; simp [hnx i]
      rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ hk h)]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [embedMat_apply_k hk]
    rw [hsum]; by_cases hb : ∃ j, k j = b
    · obtain ⟨j, rfl⟩ := hb
      have hhb : ∃ s, k s = k j := ⟨j, rfl⟩
      simp only [hhb, ↓reduceDIte]; rw [hk hhb.choose_spec, Matrix.mul_assoc, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [embedMat_apply_k hk, Matrix.diagonal_mul]; rfl
    · simp only [hb, ↓reduceDIte]; push Not at hb
      exact Finset.sum_eq_zero fun r _ ↦ by rw [embedMat_apply_off B (Or.inr hb)]; simp [hb r]
  · simp only [ha, ↓reduceDIte]; push Not at ha
    rw [Finset.sum_eq_single a]
    · rw [embedMat_apply_off A (Or.inl ha), embedMat_apply_off B (Or.inl ha)]; simp
    · intro x _ hxa; rw [embedMat_apply_off A (Or.inl ha)]; simp [hxa.symm]
    · intro hm; exact absurd (Finset.mem_univ a) hm

private lemma embedMat_mul {M N : ℕ} {k : Fin M → Fin N} (hk : Function.Injective k)
    (A B : Matrix (Fin M) (Fin M) ℝ) : embedMat k (A * B) = embedMat k A * embedMat k B := by
  ext a b
  have h := embedMat_mul_diag_apply hk (fun _ ↦ 1) A B a b
  rw [Matrix.diagonal_one, Matrix.mul_one] at h
  have h1 : (fun _ : Fin M ↦ (1 : ℝ)) = (fun _ ↦ (1 : ℝ)) ∘ k := rfl
  rw [h, ← h1, Matrix.diagonal_one, Matrix.mul_one]; rfl

private lemma embedMat_orth {M N : ℕ} {k : Fin M → Fin N} (hk : Function.Injective k)
    (w : Fin N → ℝ) (A : Matrix (Fin M) (Fin M) ℝ)
    (horth : Aᵀ * Matrix.diagonal (w ∘ k) * A = Matrix.diagonal (w ∘ k)) :
    (embedMat k A)ᵀ * Matrix.diagonal w * embedMat k A = Matrix.diagonal w := by
  rw [embedMat_transpose hk]; ext a b
  rw [embedMat_mul_diag_apply hk w Aᵀ A a b, horth]
  by_cases ha : ∃ i, k i = a
  · obtain ⟨i, rfl⟩ := ha
    have hha : ∃ r, k r = k i := ⟨i, rfl⟩
    simp only [hha, ↓reduceDIte]; rw [hk hha.choose_spec]
    by_cases hb : ∃ j, k j = b
    · obtain ⟨j, rfl⟩ := hb
      have hhb : ∃ s, k s = k j := ⟨j, rfl⟩
      simp only [hhb, ↓reduceDIte]
      rw [hk hhb.choose_spec, Matrix.diagonal_apply, Matrix.diagonal_apply]
      by_cases hij : i = j <;> simp [hij, hk.eq_iff]
    · simp only [hb, ↓reduceDIte]; push Not at hb; simp [hb i]
  · simp only [ha, ↓reduceDIte]; simp [Matrix.diagonal_apply]

private lemma embedMat_det {M N : ℕ} {k : Fin M → Fin N} (hk : Function.Injective k)
    (A : Matrix (Fin M) (Fin M) ℝ) : (embedMat k A).det = A.det := by
  let P : Fin N → Prop := fun x ↦ ∃ i, k i = x
  classical
  let e : {x : Fin N // P x} ⊕ {x : Fin N // ¬ P x} ≃ Fin N := Equiv.sumCompl P
  have hblock : (embedMat k A).submatrix e e = Matrix.fromBlocks
      (Matrix.of fun a b : {x : Fin N // P x} ↦ embedMat k A a.1 b.1) 0 0 1 := by
    ext a b; rcases a with ⟨a, ha⟩ | ⟨a, ha⟩ <;> rcases b with ⟨b, hb⟩ | ⟨b, hb⟩
    · rfl
    · have hb' : ∀ j, k j ≠ b := fun j hj ↦ hb ⟨j, hj⟩
      simp [e, embedMat_apply_off A (Or.inr hb'), show a ≠ b from fun h ↦ hb (h ▸ ha)]
    · have ha' : ∀ i, k i ≠ a := fun i hi ↦ ha ⟨i, hi⟩
      simp [e, embedMat_apply_off A (Or.inl ha'), show a ≠ b from fun h ↦ ha (h.symm ▸ hb)]
    · have ha' : ∀ i, k i ≠ a := fun i hi ↦ ha ⟨i, hi⟩
      simp [e, embedMat_apply_off A (Or.inl ha'), Matrix.one_apply, Subtype.ext_iff]
  rw [← Matrix.det_submatrix_equiv_self e, hblock, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one]
  let f : Fin M ≃ {x : Fin N // P x} := Equiv.ofBijective (fun i ↦ ⟨k i, i, rfl⟩)
    ⟨fun _ _ h ↦ hk (congrArg Subtype.val h), fun ⟨_, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
  rw [← Matrix.det_submatrix_equiv_self f]; congr 1; ext i j
  exact embedMat_apply_k hk A i j

private lemma embedMat_mulVec {M N : ℕ} {k : Fin M → Fin N} (hk : Function.Injective k)
    (A : Matrix (Fin M) (Fin M) ℝ) (v : Fin N → ℝ) :
    (∀ i, (embedMat k A *ᵥ v) (k i) = (A *ᵥ (v ∘ k)) i) ∧
    (∀ x, (∀ i, k i ≠ x) → (embedMat k A *ᵥ v) x = v x) := by
  classical
  refine ⟨fun i ↦ ?_, fun x hx ↦ ?_⟩
  · simp only [Matrix.mulVec, dotProduct]
    have hsub : ∑ y : Fin N, embedMat k A (k i) y * v y =
        ∑ y ∈ Finset.univ.image k, embedMat k A (k i) y * v y := by
      symm; refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_
      have hny : ∀ r, k r ≠ y := fun r hr ↦ hy (Finset.mem_image.2 ⟨r, Finset.mem_univ r, hr⟩)
      rw [embedMat_apply_off A (Or.inr hny)]; simp [hny i]
    rw [hsub, Finset.sum_image (fun _ _ _ _ h ↦ hk h)]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [embedMat_apply_k hk]; rfl
  · simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_eq_single x]
    · rw [embedMat_apply_off A (Or.inl hx)]; simp
    · intro y _ hyx; rw [embedMat_apply_off A (Or.inl hx)]; simp [hyx.symm]
    · intro hm; exact absurd (Finset.mem_univ x) hm

private lemma embedMat_comp {L M N : ℕ} {k₁ : Fin L → Fin M} {k₂ : Fin M → Fin N}
    (hk₁ : Function.Injective k₁) (hk₂ : Function.Injective k₂) (A : Matrix (Fin L) (Fin L) ℝ) :
    embedMat k₂ (embedMat k₁ A) = embedMat (k₂ ∘ k₁) A := by
  ext a b; by_cases ha : ∃ i, (k₂ ∘ k₁) i = a
  · obtain ⟨i, rfl⟩ := ha; by_cases hb : ∃ j, (k₂ ∘ k₁) j = b
    · obtain ⟨j, rfl⟩ := hb
      rw [embedMat_apply_k (hk₂.comp hk₁) A i j]
      exact (embedMat_apply_k hk₂ _ (k₁ i) (k₁ j)).trans (embedMat_apply_k hk₁ A i j)
    · push Not at hb; rw [embedMat_apply_off A (Or.inr hb)]
      by_cases hb2 : ∃ m, k₂ m = b
      · obtain ⟨m, rfl⟩ := hb2
        rw [show (k₂ ∘ k₁) i = k₂ (k₁ i) from rfl, embedMat_apply_k hk₂]
        have hnb1 : ∀ j, k₁ j ≠ m := fun j hj ↦ hb j (congrArg k₂ hj)
        rw [embedMat_apply_off A (Or.inr hnb1)]; simp [hk₂.eq_iff]
      · push Not at hb2; rw [embedMat_apply_off _ (Or.inr hb2)]
  · push Not at ha; rw [embedMat_apply_off A (Or.inl ha)]
    by_cases ha2 : ∃ m, k₂ m = a
    · obtain ⟨m, rfl⟩ := ha2; have hna1 : ∀ i, k₁ i ≠ m := fun i hi ↦ ha i (congrArg k₂ hi)
      by_cases hb2 : ∃ n, k₂ n = b
      · obtain ⟨n, rfl⟩ := hb2; rw [embedMat_apply_k hk₂, embedMat_apply_off A (Or.inl hna1)]
        simp [hk₂.eq_iff]
      · push Not at hb2; rw [embedMat_apply_off _ (Or.inr hb2)]
    · push Not at ha2; rw [embedMat_apply_off _ (Or.inl ha2)]

private lemma isPolyMatrixMap_embedMat {M N : ℕ} {k : Fin M → Fin N} (hk : Function.Injective k) :
    IsPolyMatrixMap (embedMat k) := by
  classical
  refine ⟨fun a b ↦
    if ha : ∃ i, k i = a then
      if hb : ∃ j, k j = b then X (ha.choose, hb.choose) else 0
    else if a = b then 1 else 0, fun A a b ↦ ?_⟩
  dsimp only
  by_cases ha : ∃ i, k i = a
  · obtain ⟨i, rfl⟩ := ha
    have hha : ∃ r, k r = k i := ⟨i, rfl⟩
    simp only [hha, ↓reduceDIte]; rw [hk hha.choose_spec]
    by_cases hb : ∃ j, k j = b
    · obtain ⟨j, rfl⟩ := hb
      have hhb : ∃ s, k s = k j := ⟨j, rfl⟩
      simp only [hhb, ↓reduceDIte]; rw [hk hhb.choose_spec, embedMat_apply_k hk]; simp
    · simp only [hb, ↓reduceDIte]; push Not at hb; rw [embedMat_apply_off A (Or.inr hb)]
      simp [hb i]
  · simp only [ha, ↓reduceDIte]; push Not at ha; rw [embedMat_apply_off A (Or.inl ha)]
    split_ifs <;> simp

private noncomputable def embedGL {M N : ℕ} {k : Fin M → Fin N} (hk : Function.Injective k) :
    GL (Fin M) ℝ →* GL (Fin N) ℝ where
  toFun g :=
    { val := embedMat k g
      inv := embedMat k (g⁻¹ : GL (Fin M) ℝ)
      val_inv := by rw [← embedMat_mul hk, ← Units.val_mul, mul_inv_cancel, Units.val_one,
        embedMat_one hk]
      inv_val := by rw [← embedMat_mul hk, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        embedMat_one hk] }
  map_one' := Units.ext (embedMat_one hk)
  map_mul' a b := Units.ext (embedMat_mul hk a b)

private lemma embedGL_mem_specialOrthogonalDiag {M N : ℕ} {k : Fin M → Fin N}
    (hk : Function.Injective k) {w : Fin N → ℝ} {g : GL (Fin M) ℝ}
    (hg : g ∈ specialOrthogonalDiag (w ∘ k)) : embedGL hk g ∈ specialOrthogonalDiag w := by
  rw [mem_specialOrthogonalDiag_iff] at hg ⊢
  exact ⟨embedMat_orth hk w g hg.1, by change (embedMat k g).det = 1; rw [embedMat_det hk, hg.2]⟩

private lemma fin_pair_inj {N : ℕ} {i j : Fin N} (hij : i ≠ j) : Function.Injective ![i, j] := by
  intro a b hab; fin_cases a <;> fin_cases b <;>
    first | rfl | exact absurd hab hij | exact absurd hab.symm hij

private lemma embedMat_pair_apply {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin N) :
    embedMat ![i, j] A a b =
      if a = i ∧ b = i then A 0 0 else if a = i ∧ b = j then A 0 1
      else if a = j ∧ b = i then A 1 0 else if a = j ∧ b = j then A 1 1
      else if a = b then 1 else 0 := by
  have hk := fin_pair_inj hij
  by_cases hai : a = i
  · by_cases hbi : b = i
    · rw [hai, hbi]; simpa [hij] using embedMat_apply_k hk A 0 0
    · by_cases hbj : b = j
      · rw [hai, hbj]; simpa [hij, hij.symm] using embedMat_apply_k hk A 0 1
      · rw [embedMat_apply_off A (Or.inr fun r ↦ by
          fin_cases r <;> simp [Ne.symm hbi, Ne.symm hbj])]
        simp [hai, hbi, hbj]
  · by_cases haj : a = j
    · by_cases hbi : b = i
      · rw [haj, hbi]; simpa [hij, hij.symm] using embedMat_apply_k hk A 1 0
      · by_cases hbj : b = j
        · rw [haj, hbj]; simpa [hij, hij.symm] using embedMat_apply_k hk A 1 1
        · rw [embedMat_apply_off A (Or.inr fun r ↦ by
            fin_cases r <;> simp [Ne.symm hbi, Ne.symm hbj])]
          simp [haj, hbi, hbj]
    · rw [embedMat_apply_off A (Or.inl fun r ↦ by fin_cases r <;> simp [Ne.symm hai, Ne.symm haj])]
      simp [hai, haj]

private lemma fin_triple_inj {N : ℕ} {x₀ x₁ x₂ : Fin N}
    (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂) (h12 : x₁ ≠ x₂) : Function.Injective ![x₀, x₁, x₂] := by
  intro a b hab; fin_cases a <;> fin_cases b <;> first
    | rfl | exact absurd hab h01 | exact absurd hab h02 | exact absurd hab h12
    | exact absurd hab.symm h01 | exact absurd hab.symm h02 | exact absurd hab.symm h12

end BlockEmbed

/-! ## Plane Givens Rotations, Hyperbolic Boosts, and Rational Curves -/

section PlaneGenerators

private def rot2Mat (c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then c else if i = 0 ∧ j = 1 then -s
    else if i = 1 ∧ j = 0 then s else c

private def rot2GL {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) : GL (Fin 2) ℝ where
  val := rot2Mat c s
  inv := rot2Mat c (-s)
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;> (
      simp only [rot2Mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, true_and, false_and,
        and_true, and_false, ↓reduceIte]
      first | ring1 | linear_combination hcs)
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;> (
      simp only [rot2Mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.one_apply,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, true_and, false_and,
        and_true, and_false, ↓reduceIte]
      first | ring1 | linear_combination hcs)

private noncomputable def givensGL {n : ℕ} {i j : Fin n} (hij : i ≠ j) {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) : GL (Fin n) ℝ :=
  embedGL (fin_pair_inj hij) (rot2GL hcs)

private lemma givensGL_mem_specialOrthogonalDiag {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {w : Fin n → ℝ} (hw : w i = w j) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    givensGL hij hcs ∈ specialOrthogonalDiag w := by
  refine embedGL_mem_specialOrthogonalDiag (fin_pair_inj hij) ?_
  rw [mem_specialOrthogonalDiag_iff]; refine ⟨?_, ?_⟩
  · rw [Matrix.mul_assoc]; ext a b; fin_cases a <;> fin_cases b <;> (
      simp only [rot2GL, rot2Mat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Matrix.of_apply, Matrix.diagonal_apply, Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero,
        and_true, and_false, ↓reduceIte, hw]
      first | ring1 | linear_combination w j * hcs)
  · change (rot2Mat c s).det = 1; rw [Matrix.det_fin_two]; simp only [rot2Mat, Matrix.of_apply,
      true_and, false_and, ↓reduceIte, Fin.isValue, Fin.reduceEq]; linear_combination hcs

private noncomputable def ratCos (t : ℝ) : ℝ := (1 - t ^ 2) / (1 + t ^ 2)

private noncomputable def ratSin (t : ℝ) : ℝ := 2 * t / (1 + t ^ 2)

private lemma ratCos_sq_add_ratSin_sq (t : ℝ) : ratCos t ^ 2 + ratSin t ^ 2 = 1 := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  simp only [ratCos, ratSin]; field_simp [hden]; ring

private noncomputable def givensRatGL {n : ℕ} {i j : Fin n} (hij : i ≠ j) (t : ℝ) :
    GL (Fin n) ℝ :=
  givensGL hij (ratCos_sq_add_ratSin_sq t)

private lemma givensRatGL_zero {n : ℕ} {i j : Fin n} (hij : i ≠ j) : givensRatGL hij 0 = 1 := by
  have h1 : rot2GL (ratCos_sq_add_ratSin_sq 0) = 1 := Units.ext <| by
    ext a b; fin_cases a <;> fin_cases b <;> simp [rot2GL, rot2Mat, ratCos, ratSin]
  rw [givensRatGL, givensGL, h1, map_one]

private lemma givensGL_mem_closure_givensRatGL {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    givensGL hij hcs ∈ Subgroup.closure (Set.range (givensRatGL hij)) := by
  by_cases hc : c = -1
  · subst hc; have hs : s = 0 := by nlinarith [sq_nonneg s]
    subst hs
    have hsq : rot2GL (ratCos_sq_add_ratSin_sq 1) ^ 2 = rot2GL hcs := by
      rw [sq]; apply Units.ext; ext a b; fin_cases a <;> fin_cases b <;>
        simp [rot2GL, rot2Mat, ratCos, ratSin, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    have hpow : givensRatGL hij 1 ^ 2 = givensGL hij hcs := by
      rw [givensRatGL, givensGL, ← map_pow, hsq]; rfl
    rw [← hpow]; exact Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_range_self 1)) 2
  · have h1c : 1 + c ≠ 0 := fun h ↦ hc (by linarith)
    let t : ℝ := s / (1 + c)
    have hden : 1 + t ^ 2 ≠ 0 := by positivity
    have hcos : ratCos t = c := by
      simp only [ratCos, t]; field_simp [h1c, hden]; linear_combination -(1 + c) * hcs
    have hsin : ratSin t = s := by
      simp only [ratSin, t]; field_simp [h1c, hden]; linear_combination -s * hcs
    have heq : givensRatGL hij t = givensGL hij hcs := by
      apply congrArg (embedGL (fin_pair_inj hij))
      exact Units.ext <| by
        ext a b; fin_cases a <;> fin_cases b <;> simp [rot2GL, rot2Mat, hcos, hsin]
    rw [← heq]; exact Subgroup.subset_closure (Set.mem_range_self t)

private lemma castAdd_ne_natAdd {p q : ℕ} (i : Fin p) (j : Fin q) :
    Fin.castAdd q i ≠ Fin.natAdd p j := fun h ↦ by
  have := congrArg Fin.val h; simp at this; omega

private noncomputable def boost2Mat (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then (t + t⁻¹) / 2 else (t - t⁻¹) / 2

private noncomputable def boost2GL (t : ℝˣ) : GL (Fin 2) ℝ where
  val := boost2Mat t
  inv := boost2Mat (t⁻¹ : ℝˣ)
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [boost2Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [t.ne_zero] <;> ring
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [boost2Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [t.ne_zero] <;> ring

private noncomputable def boostCurveGL (p q : ℕ) (i : Fin p) (j : Fin q) (t : ℝˣ) :
    GL (Fin (p + q)) ℝ :=
  embedGL (fin_pair_inj (castAdd_ne_natAdd i j)) (boost2GL t)

private lemma boostCurveGL_one (p q : ℕ) (i : Fin p) (j : Fin q) :
    boostCurveGL p q i j 1 = 1 := by
  have h1 : boost2GL 1 = 1 := Units.ext <| by
    ext a b; fin_cases a <;> fin_cases b <;> simp [boost2GL, boost2Mat]
  rw [boostCurveGL, h1, map_one]

private lemma boostCurveGL_mem_specialOrthogonalPQ (p q : ℕ) (i : Fin p) (j : Fin q) (t : ℝˣ) :
    boostCurveGL p q i j t ∈ specialOrthogonalPQ p q := by
  refine embedGL_mem_specialOrthogonalDiag (fin_pair_inj (castAdd_ne_natAdd i j)) ?_
  rw [mem_specialOrthogonalDiag_iff]; refine ⟨?_, ?_⟩
  · rw [Matrix.mul_assoc]; ext a b; fin_cases a <;> fin_cases b <;>
      simp [boost2GL, boost2Mat, Matrix.mul_apply, Fin.sum_univ_two] <;>
      field_simp [t.ne_zero] <;> ring
  · change (boost2Mat t).det = 1; rw [Matrix.det_fin_two]
    simp only [boost2Mat, Matrix.of_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    field_simp [t.ne_zero]; ring

private lemma exists_boostCurveGL_eq_boost {a b : ℝ} (hab : a ^ 2 - b ^ 2 = 1) :
    ∃ t : ℝˣ, (boost2GL t : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of fun r s ↦ if r = s then a else b := by
  have hprod : (a + b) * (a - b) = 1 := by linear_combination hab
  let t : ℝˣ := Units.mk0 (a + b) (left_ne_zero_of_mul_eq_one hprod)
  have hinv : (a + b)⁻¹ = a - b := inv_eq_of_mul_eq_one_right hprod
  refine ⟨t, ?_⟩
  ext r s; change boost2Mat (a + b) r s = _
  simp only [boost2Mat, Matrix.of_apply, hinv]
  split_ifs <;> ring

end PlaneGenerators

/-! ## Polynomial Clearing and Zariski Connectedness of Curves -/

section ZariskiCurves

private lemma exists_poly_clearing {N : ℕ} (A : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (B : Fin N → Fin N → Polynomial ℝ) (D : Polynomial ℝ) {S : Set ℝ}
    (hAB : ∀ t ∈ S, D.eval t ≠ 0 ∧ ∀ i j, A t i j = (B i j).eval t / D.eval t)
    (q : MvPolynomial (Fin N × Fin N) ℝ) :
    ∃ (d : ℕ) (Q : Polynomial ℝ), ∀ t ∈ S, (D.eval t) ^ d * matrixEval (A t) q = Q.eval t := by
  induction q using MvPolynomial.induction_on with
  | C a => exact ⟨0, Polynomial.C a, fun _ _ ↦ by simp⟩
  | add q₁ q₂ h₁ h₂ =>
    obtain ⟨d₁, Q₁, hQ₁⟩ := h₁; obtain ⟨d₂, Q₂, hQ₂⟩ := h₂
    refine ⟨d₁ + d₂, D ^ d₂ * Q₁ + D ^ d₁ * Q₂, fun t ht ↦ ?_⟩
    simp only [matrixEval_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      ← hQ₁ t ht, ← hQ₂ t ht, pow_add]
    ring
  | mul_X q kl hq =>
    obtain ⟨d, Q, hQ⟩ := hq
    refine ⟨d + 1, Q * B kl.1 kl.2, fun t ht ↦ ?_⟩
    obtain ⟨hDt, hAt⟩ := hAB t ht
    simp only [matrixEval_mul, matrixEval_X, hAt kl.1 kl.2, Polynomial.eval_mul, ← hQ t ht,
      pow_succ]
    field_simp [hDt]

private lemma isZariskiConnected_ratCurve {N : ℕ} (A : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (B : Fin N → Fin N → Polynomial ℝ) (D : Polynomial ℝ) {S : Set ℝ} (hS : S.Infinite)
    (hAB : ∀ t ∈ S, D.eval t ≠ 0 ∧ ∀ i j, A t i j = (B i j).eval t / D.eval t) :
    IsZariskiConnected (A '' S) := by
  rw [isZariskiConnected_def]
  refine ⟨hS.nonempty.image A, fun U V hU hV hsub _ ↦ ?_⟩
  by_contra hnot; rw [not_or] at hnot
  obtain ⟨_, ⟨a, haS, rfl⟩, haU⟩ := Set.not_subset.1 hnot.1
  obtain ⟨_, ⟨b, hbS, rfl⟩, hbV⟩ := Set.not_subset.1 hnot.2
  have haCl : A a ∉ matrixZariskiClosure U := hU.closure_eq.symm ▸ haU
  have hbCl : A b ∉ matrixZariskiClosure V := hV.closure_eq.symm ▸ hbV
  rw [mem_matrixZariskiClosure_iff] at haCl hbCl; push Not at haCl hbCl
  obtain ⟨p, hpU, hpA⟩ := haCl; obtain ⟨q, hqV, hqB⟩ := hbCl
  obtain ⟨dp, Rp, hRp⟩ := exists_poly_clearing A B D hAB p
  obtain ⟨dq, Rq, hRq⟩ := exists_poly_clearing A B D hAB q
  have hRp0 : Rp ≠ 0 := fun h ↦ hpA <| by
    have hmul : D.eval a ^ dp * matrixEval (A a) p = 0 := by rw [hRp a haS, h, Polynomial.eval_zero]
    exact (mul_eq_zero.1 hmul).resolve_left (pow_ne_zero dp (hAB a haS).1)
  have hRq0 : Rq ≠ 0 := fun h ↦ hqB <| by
    have hmul : D.eval b ^ dq * matrixEval (A b) q = 0 := by rw [hRq b hbS, h, Polynomial.eval_zero]
    exact (mul_eq_zero.1 hmul).resolve_left (pow_ne_zero dq (hAB b hbS).1)
  refine hS.not_finite ((Rp * Rq).roots.toFinset.finite_toSet.subset fun t ht ↦ ?_)
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (mul_ne_zero hRp0 hRq0),
    Polynomial.IsRoot, Polynomial.eval_mul]
  rcases hsub ⟨t, ht, rfl⟩ with htU | htV
  · rw [← hRp t ht, hpU _ htU, mul_zero, zero_mul]
  · rw [← hRq t ht, hqV _ htV, mul_zero, mul_zero]

private lemma isZariskiConnected_rot2Rat :
    IsZariskiConnected (Set.range fun t : ℝ ↦ rot2Mat (ratCos t) (ratSin t)) := by
  let B : Fin 2 → Fin 2 → Polynomial ℝ := fun a b ↦
    if a = 0 ∧ b = 0 then 1 - Polynomial.X ^ 2 else if a = 0 ∧ b = 1 then -(2 * Polynomial.X)
    else if a = 1 ∧ b = 0 then 2 * Polynomial.X else 1 - Polynomial.X ^ 2
  rw [← Set.image_univ]
  refine isZariskiConnected_ratCurve (fun t ↦ rot2Mat (ratCos t) (ratSin t)) B
    (Polynomial.X ^ 2 + 1) Set.infinite_univ fun t _ ↦ ?_
  have hden : (Polynomial.X ^ 2 + 1 : Polynomial ℝ).eval t ≠ 0 := by
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
      ne_eq]
    positivity
  refine ⟨hden, fun a b ↦ ?_⟩
  fin_cases a <;> fin_cases b <;> simp [rot2Mat, ratCos, ratSin, B] <;> field_simp [hden] <;> ring

private lemma isZariskiConnected_boost2Curve :
    IsZariskiConnected (Set.range fun t : ℝˣ ↦ (boost2GL t : Matrix (Fin 2) (Fin 2) ℝ)) := by
  let B : Fin 2 → Fin 2 → Polynomial ℝ := fun a b ↦
    if a = b then Polynomial.C (1 / 2 : ℝ) * (Polynomial.X ^ 2 + 1)
    else Polynomial.C (1 / 2 : ℝ) * (Polynomial.X ^ 2 - 1)
  have heq : Set.range (fun t : ℝˣ ↦ (boost2GL t : Matrix (Fin 2) (Fin 2) ℝ)) =
      boost2Mat '' (Set.univ \ ({0} : Set ℝ)) := by
    ext M; simp only [Set.mem_range, Set.mem_image, Set.mem_sdiff, Set.mem_univ,
      Set.mem_singleton_iff, true_and]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, t.ne_zero, ht⟩, fun ⟨t, ht, hM⟩ ↦ ⟨Units.mk0 t ht, hM⟩⟩
  rw [heq]; refine isZariskiConnected_ratCurve boost2Mat B Polynomial.X
    (Set.infinite_univ.sdiff (Set.finite_singleton 0)) fun t ht ↦ ?_
  have ht0 : t ≠ 0 := ht.2
  refine ⟨by simpa using ht0, fun a b ↦ ?_⟩
  fin_cases a <;> fin_cases b <;> simp [boost2Mat, B] <;> field_simp [ht0]

private lemma isZariskiConnected_of_generated {N : ℕ} {G : Subgroup (GL (Fin N) ℝ)}
    {ι : Type*} (C : ι → Set (GL (Fin N) ℝ))
    (h1 : ∀ α, (1 : GL (Fin N) ℝ) ∈ C α) (hCsub : ∀ α, C α ⊆ G)
    (hCconn : ∀ α, IsZariskiConnected (((↑) : GL (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ) '' C α))
    (hgen : G ≤ Subgroup.closure (⋃ α, C α)) :
    IsZariskiConnected (glMatrixSet G) := by
  rw [isZariskiConnected_def]; refine ⟨glMatrixSet_nonempty G, fun U V hU hV hsub hdisj ↦ ?_⟩
  have hstep : ∀ {W : Set (Matrix (Fin N) (Fin N) ℝ)}, (W = U ∨ W = V) →
      (1 : Matrix (Fin N) (Fin N) ℝ) ∈ W → glMatrixSet G ⊆ W := by
    intro W hWUV h1W
    let S : Subgroup (GL (Fin N) ℝ) :=
      { carrier := {y : GL (Fin N) ℝ | y ∈ G ∧
          ∀ k ∈ G, ((k : Matrix (Fin N) (Fin N) ℝ) ∈ W ↔
            ((k * y : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) ∈ W)}
        one_mem' := ⟨G.one_mem, fun _ _ ↦ by simp⟩
        mul_mem' := fun {y₁ y₂} ⟨hy₁, h₁⟩ ⟨hy₂, h₂⟩ ↦ ⟨G.mul_mem hy₁ hy₂, fun k hk ↦
          (h₁ k hk).trans (by simpa [mul_assoc] using h₂ (k * y₁) (G.mul_mem hk hy₁))⟩
        inv_mem' := fun {y} ⟨hy, hy_iff⟩ ↦ ⟨G.inv_mem hy, fun k hk ↦ by
          simpa [mul_assoc] using (hy_iff (k * y⁻¹) (G.mul_mem hk (G.inv_mem hy))).symm⟩ }
    have hcl : Subgroup.closure (⋃ α, C α) ≤ S := (Subgroup.closure_le S).2 <| by
      rintro y hy; rcases Set.mem_iUnion.1 hy with ⟨α, hyα⟩
      refine ⟨hCsub α hyα, fun k hk ↦ ?_⟩
      let D : Set (Matrix (Fin N) (Fin N) ℝ) :=
        ((k : Matrix (Fin N) (Fin N) ℝ) * ·) ''
          (((↑) : GL (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ) '' C α)
      have hDc : IsZariskiConnected D := (isPolyMatrixMap_mul_left _).isZariskiConnected_image
        (hCconn α)
      have hDsub : D ⊆ glMatrixSet G := by
        rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨k * x, G.mul_mem hk (hCsub α hx), rfl⟩
      have hdisjD := hdisj.mono (Set.inter_subset_inter_left U hDsub)
        (Set.inter_subset_inter_left V hDsub)
      have hkD : (k : Matrix (Fin N) (Fin N) ℝ) ∈ D := ⟨1, ⟨1, h1 α, rfl⟩, mul_one _⟩
      have hkyD : ((k * y : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) ∈ D :=
        ⟨y, ⟨y, hyα, rfl⟩, rfl⟩
      rcases hDc.2 U V hU hV (hDsub.trans hsub) hdisjD with hDU | hDV <;>
        rcases hWUV with rfl | rfl
      · exact ⟨fun _ ↦ hDU hkyD, fun _ ↦ hDU hkD⟩
      · exact ⟨fun h ↦ absurd h fun hkV ↦ Set.disjoint_left.1 hdisjD ⟨hkD, hDU hkD⟩ ⟨hkD, hkV⟩,
          fun h ↦ absurd h fun hkyV ↦ Set.disjoint_left.1 hdisjD ⟨hkyD, hDU hkyD⟩ ⟨hkyD, hkyV⟩⟩
      · exact ⟨fun h ↦ absurd h fun hkU ↦ Set.disjoint_left.1 hdisjD ⟨hkD, hkU⟩ ⟨hkD, hDV hkD⟩,
          fun h ↦ absurd h fun hkyU ↦ Set.disjoint_left.1 hdisjD ⟨hkyD, hkyU⟩ ⟨hkyD, hDV hkyD⟩⟩
      · exact ⟨fun _ ↦ hDV hkyD, fun _ ↦ hDV hkD⟩
    rintro _ ⟨g, hg, rfl⟩; simpa using ((hcl (hgen hg)).2 1 G.one_mem).1 h1W
  exact (hsub ⟨1, G.one_mem, rfl⟩).imp (hstep (Or.inl rfl)) (hstep (Or.inr rfl))

end ZariskiCurves

/-! ## Column Reduction and Generation of `SO(p, q)` -/

section ColumnReduction

private lemma row_eq_single_of_col_eq_single {N : ℕ} {w : Fin N → ℝ} (hw : ∀ k, w k ≠ 0)
    {g : GL (Fin N) ℝ} (hg : g ∈ specialOrthogonalDiag w) {i₀ : Fin N}
    (hcol : ∀ a, (g : Matrix (Fin N) (Fin N) ℝ) a i₀ = if a = i₀ then 1 else 0) (b : Fin N) :
    (g : Matrix (Fin N) (Fin N) ℝ) i₀ b = if b = i₀ then 1 else 0 := by
  by_cases hbi : b = i₀
  · subst hbi; simpa using hcol b
  · have hEq := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M i₀ b)
      (mem_specialOrthogonalDiag_iff.1 hg).1
    rw [Matrix.mul_assoc, Matrix.mul_apply] at hEq
    simp_rw [Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.diagonal_apply] at hEq
    have hsum : ∑ k : Fin N, (g : Matrix (Fin N) (Fin N) ℝ) k i₀ *
        (w k * (g : Matrix (Fin N) (Fin N) ℝ) k b) =
        w i₀ * (g : Matrix (Fin N) (Fin N) ℝ) i₀ b := by
      rw [Finset.sum_eq_single i₀]
      · simp [hcol i₀]
      · intro k _ hki; simp [hcol k, hki]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [hsum, ite_eq_right (fun h ↦ hbi h.symm)] at hEq
    rw [ite_eq_right (fun h ↦ hbi h)]; exact (mul_eq_zero.1 hEq).resolve_left (hw i₀)

private lemma exists_embedGL_eq_of_col_eq_single {M N : ℕ} (k : Fin M → Fin N)
    (hk : Function.Injective k) {i₀ : Fin N} (hi₀ : ∀ i, k i ≠ i₀)
    (hcov : ∀ x : Fin N, x = i₀ ∨ ∃ i, k i = x) {w : Fin N → ℝ} (hw : ∀ x, w x ≠ 0)
    {g : GL (Fin N) ℝ} (hg : g ∈ specialOrthogonalDiag w)
    (hcol : ∀ a, (g : Matrix (Fin N) (Fin N) ℝ) a i₀ = if a = i₀ then 1 else 0) :
    ∃ h : GL (Fin M) ℝ, h ∈ specialOrthogonalDiag (w ∘ k) ∧ embedGL hk h = g := by
  have hrow := row_eq_single_of_col_eq_single hw hg hcol
  have hcol_inv : ∀ a, ((g⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) a i₀ =
      if a = i₀ then 1 else 0 := fun a ↦ by
    have hmul := congrArg (fun X : Matrix (Fin N) (Fin N) ℝ ↦ (X *ᵥ Pi.single i₀ (1 : ℝ)) a)
      g.inv_mul
    have hge : (g : Matrix (Fin N) (Fin N) ℝ) *ᵥ Pi.single i₀ (1 : ℝ) = Pi.single i₀ 1 := by
      ext x; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i₀]
      · rw [Pi.single_eq_same, mul_one, Pi.single_apply, hcol x]
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · intro hm; exact absurd (Finset.mem_univ i₀) hm
    rw [← Matrix.mulVec_mulVec, hge] at hmul
    have hlhs : (((g⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) *ᵥ Pi.single i₀ (1 : ℝ)) a =
        ((g⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) a i₀ := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single i₀]
      · simp
      · intro r _ hr; simp [Pi.single_eq_of_ne hr]
      · intro hm; exact absurd (Finset.mem_univ i₀) hm
    rw [hlhs, Matrix.one_mulVec, Pi.single_apply] at hmul; exact hmul
  have hrow_inv := row_eq_single_of_col_eq_single hw (inv_mem hg) hcol_inv
  have hblock : ∀ {u : GL (Fin N) ℝ},
      (∀ a, (u : Matrix (Fin N) (Fin N) ℝ) a i₀ = if a = i₀ then 1 else 0) →
      (∀ b, (u : Matrix (Fin N) (Fin N) ℝ) i₀ b = if b = i₀ then 1 else 0) →
      (u : Matrix (Fin N) (Fin N) ℝ) =
        embedMat k ((u : Matrix (Fin N) (Fin N) ℝ).submatrix k k) := by
    intro u huc hur; ext a b
    rcases hcov a with rfl | ⟨i, rfl⟩
    · rw [embedMat_apply_off _ (Or.inl hi₀), hur b]; simp only [eq_comm]
    · rcases hcov b with rfl | ⟨j, rfl⟩
      · rw [embedMat_apply_off _ (Or.inr hi₀), huc (k i)]
      · rw [embedMat_apply_k hk]; rfl
  let A := (g : Matrix (Fin N) (Fin N) ℝ).submatrix k k
  let Ai := ((g⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ).submatrix k k
  have hg_eq : (g : Matrix (Fin N) (Fin N) ℝ) = embedMat k A := hblock hcol hrow
  have hgi_eq : ((g⁻¹ : GL (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ) = embedMat k Ai :=
    hblock hcol_inv hrow_inv
  have hinj : Function.Injective (embedMat k) := fun X Y hXY ↦ by
    ext i j
    have h := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M (k i) (k j)) hXY
    simpa [embedMat_apply_k hk] using h
  have hAAi : A * Ai = 1 := hinj <| by
    rw [embedMat_mul hk, ← hg_eq, ← hgi_eq, embedMat_one hk]; exact g.mul_inv
  have hAiA : Ai * A = 1 := hinj <| by
    rw [embedMat_mul hk, ← hg_eq, ← hgi_eq, embedMat_one hk]; exact g.inv_mul
  let h : GL (Fin M) ℝ := ⟨A, Ai, hAAi, hAiA⟩
  refine ⟨h, mem_specialOrthogonalDiag_iff.2 ⟨?_, ?_⟩, Units.ext hg_eq.symm⟩
  · ext i j
    have horth := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M (k i) (k j))
      (mem_specialOrthogonalDiag_iff.1 hg).1
    rw [hg_eq, embedMat_transpose hk, embedMat_mul_diag_apply hk w Aᵀ A (k i) (k j)] at horth
    have hhi : ∃ r, k r = k i := ⟨i, rfl⟩; have hhj : ∃ s, k s = k j := ⟨j, rfl⟩
    simp only [hhi, hhj, ↓reduceDIte] at horth
    rw [hk hhi.choose_spec, hk hhj.choose_spec] at horth
    simpa [h, Matrix.diagonal_apply, hk.eq_iff] using horth
  · rw [← embedMat_det hk A, ← hg_eq]; exact (mem_specialOrthogonalDiag_iff.1 hg).2

private lemma exists_givens_reduce_block {M N : ℕ} (hM : 1 ≤ M) (k : Fin M → Fin N)
    (hk : Function.Injective k) (v : Fin N → ℝ) :
    ∃ L : GL (Fin N) ℝ,
      L ∈ Subgroup.closure (⋃ (j : Fin M) (hj : (⟨0, hM⟩ : Fin M) ≠ j),
        Set.range (givensRatGL (hk.ne hj))) ∧
      (∀ t : Fin M, 1 ≤ t.val → ((L : Matrix (Fin N) (Fin N) ℝ) *ᵥ v) (k t) = 0) ∧
      (∀ x : Fin N, (∀ t : Fin M, x ≠ k t) → ((L : Matrix (Fin N) (Fin N) ℝ) *ᵥ v) x = v x) := by
  let m0 : Fin M := ⟨0, hM⟩
  let H := Subgroup.closure (⋃ (j : Fin M) (hj : m0 ≠ j), Set.range (givensRatGL (hk.ne hj)))
  have hstep : ∀ n : ℕ, n ≤ M → ∃ L ∈ H,
      (∀ t : Fin M, 1 ≤ t.val → t.val < n → ((L : Matrix (Fin N) (Fin N) ℝ) *ᵥ v) (k t) = 0) ∧
      (∀ x : Fin N, (∀ t : Fin M, x ≠ k t) → ((L : Matrix (Fin N) (Fin N) ℝ) *ᵥ v) x = v x) := by
    intro n hn; induction n with
    | zero => exact ⟨1, H.one_mem, fun _ _ ht ↦ by omega, fun _ _ ↦ by simp⟩
    | succ n ih =>
      obtain ⟨L, hLH, hLz, hLout⟩ := ih (by omega)
      by_cases hn0 : n = 0
      · exact ⟨L, hLH, fun t ht1 htn ↦ by omega, hLout⟩
      · let mn : Fin M := ⟨n, hn⟩
        have hne : m0 ≠ mn := fun h ↦ hn0 (congrArg Fin.val h).symm
        let w : Fin N → ℝ := (L : Matrix (Fin N) (Fin N) ℝ) *ᵥ v
        by_cases hw0 : w (k m0) = 0 ∧ w (k mn) = 0
        · refine ⟨L, hLH, fun t ht1 htn ↦ ?_, hLout⟩
          by_cases htn_eq : t.val = n
          · rw [show t = mn from Fin.ext htn_eq]; exact hw0.2
          · exact hLz t ht1 (by omega)
        · let r : ℝ := Real.sqrt (w (k m0) ^ 2 + w (k mn) ^ 2)
          have hrpos : 0 < r := by
            rcases not_and_or.1 hw0 with h | h <;> exact Real.sqrt_pos.2 (by positivity)
          have hr2 : r ^ 2 = w (k m0) ^ 2 + w (k mn) ^ 2 := Real.sq_sqrt (by positivity)
          let c : ℝ := w (k m0) / r; let s : ℝ := -w (k mn) / r
          have hcs : c ^ 2 + s ^ 2 = 1 := by
            dsimp only [c, s]; field_simp [hrpos.ne']; linarith [hr2]
          let G := givensGL (hk.ne hne) hcs
          have hGH : G ∈ H := by
            have hle : Subgroup.closure (Set.range (givensRatGL (hk.ne hne))) ≤ H :=
              Subgroup.closure_mono (Set.subset_iUnion_of_subset mn
                (Set.subset_iUnion_of_subset hne (Set.Subset.refl _)))
            exact hle (givensGL_mem_closure_givensRatGL (hk.ne hne) hcs)
          obtain ⟨hGm, hGout⟩ := embedMat_mulVec (fin_pair_inj (hk.ne hne)) (rot2Mat c s) w
          refine ⟨G * L, H.mul_mem hGH hLH, fun t ht1 htn ↦ ?_, fun x hx ↦ ?_⟩
          · rw [Matrix.GeneralLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
            by_cases htn_eq : t.val = n
            · rw [show t = mn from Fin.ext htn_eq]
              have h1 := hGm 1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
              change (embedMat ![k m0, k mn] (rot2Mat c s) *ᵥ w) (k mn) = 0
              rw [h1]; simp [rot2Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, c, s]; ring
            · have htm0 : k m0 ≠ k t := fun h ↦ by
                have := congrArg Fin.val (hk h); simp [m0] at this; omega
              have htmn : k mn ≠ k t := fun h ↦ htn_eq (congrArg Fin.val (hk h)).symm
              change (embedMat ![k m0, k mn] (rot2Mat c s) *ᵥ w) (k t) = 0
              rw [hGout (k t) (fun a ↦ by fin_cases a <;> assumption)]
              exact hLz t ht1 (by omega)
          · rw [Matrix.GeneralLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
            change (embedMat ![k m0, k mn] (rot2Mat c s) *ᵥ w) x = v x
            rw [hGout x (fun a ↦ by fin_cases a <;> exact (hx _).symm)]; exact hLout x hx
  obtain ⟨L, hLH, hLz, hLout⟩ := hstep M le_rfl
  exact ⟨L, hLH, fun t ht ↦ hLz t ht t.isLt, hLout⟩

private lemma specialOrthogonal_le_closure_givens (n : ℕ) :
    specialOrthogonalDiag (fun _ : Fin n ↦ (1 : ℝ)) ≤
      Subgroup.closure (⋃ (i : Fin n) (j : Fin n) (hij : i ≠ j), Set.range (givensRatGL hij)) := by
  induction n with
  | zero => intro g _; rw [Subsingleton.elim g 1]; exact Subgroup.one_mem _
  | succ n ih =>
    intro g hg
    let H := Subgroup.closure
      (⋃ (i : Fin (n + 1)) (j : Fin (n + 1)) (hij : i ≠ j), Set.range (givensRatGL hij))
    let v : Fin (n + 1) → ℝ := fun a ↦ (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) a 0
    obtain ⟨L, hLH0, hLz, _⟩ :=
      exists_givens_reduce_block (Nat.succ_pos n) id Function.injective_id v
    have hLH : L ∈ H := (Subgroup.closure_mono fun x hx ↦ by
      rcases Set.mem_iUnion.1 hx with ⟨j, hx⟩; rcases Set.mem_iUnion.1 hx with ⟨hj, hx⟩
      exact Set.mem_iUnion.2 ⟨0, Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨hj, hx⟩⟩⟩) hLH0
    have hH_so : H ≤ specialOrthogonalDiag (fun _ : Fin (n + 1) ↦ (1 : ℝ)) :=
      (Subgroup.closure_le _).2 fun _ hx ↦ by
        rcases Set.mem_iUnion.1 hx with ⟨i, hx⟩; rcases Set.mem_iUnion.1 hx with ⟨j, hx⟩
        rcases Set.mem_iUnion.1 hx with ⟨hij, t, rfl⟩
        exact givensGL_mem_specialOrthogonalDiag hij rfl _
    let h := L * g
    have hh_so : h ∈ specialOrthogonalDiag (fun _ : Fin (n + 1) ↦ (1 : ℝ)) :=
      (specialOrthogonalDiag _).mul_mem (hH_so hLH) hg
    have hh_col : ∀ a : Fin (n + 1), a ≠ 0 →
        (h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) a 0 = 0 := fun a ha0 ↦ by
      simpa [h, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, Matrix.mulVec, dotProduct, v]
        using hLz a (Nat.pos_of_ne_zero fun hv ↦ ha0 (Fin.ext hv))
    have hsum1 : ((h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) 0 0) ^ 2 = 1 := by
      have h00 := congrArg (fun M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ ↦ M 0 0)
        (mem_specialOrthogonalDiag_iff.1 hh_so).1
      rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single 0] at h00
      · simp at h00; linear_combination h00
      · intro b _ hb0; simp [hh_col b hb0]
      · intro hm; exact absurd (Finset.mem_univ 0) hm
    have hex_pos : ∃ L' ∈ H,
        ∀ a : Fin (n + 1), ((L' * g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
          a 0 = if a = 0 then 1 else 0 := by
      rcases sq_eq_one_iff.1 hsum1 with hpos | hneg
      · exact ⟨L, hLH, fun a ↦ by by_cases ha : a = 0 <;> simp [ha, hpos, hh_col, h]⟩
      · by_cases hn0 : n = 0
        · subst hn0
          have hdet1 : (h : Matrix (Fin 1) (Fin 1) ℝ).det = 1 :=
            (mem_specialOrthogonalDiag_iff.1 hh_so).2
          rw [Matrix.det_fin_one] at hdet1; linarith
        · let i1 : Fin (n + 1) := ⟨1, by omega⟩
          have h01 : (0 : Fin (n + 1)) ≠ i1 := fun heq ↦ by
            have := congrArg Fin.val heq; simp [i1] at this
          have hcs : (-1 : ℝ) ^ 2 + 0 ^ 2 = 1 := by norm_num
          let F := givensGL h01 hcs
          have hFH : F ∈ H := by
            have hle : Subgroup.closure (Set.range (givensRatGL h01)) ≤ H :=
              Subgroup.closure_mono fun _ hx ↦
                Set.mem_iUnion.2 ⟨0, Set.mem_iUnion.2 ⟨i1, Set.mem_iUnion.2 ⟨h01, hx⟩⟩⟩
            exact hle (givensGL_mem_closure_givensRatGL h01 hcs)
          refine ⟨F * L, H.mul_mem hFH hLH, fun a ↦ ?_⟩
          let colh : Fin (n + 1) → ℝ := fun x ↦ (h : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) x 0
          have hmv : ∀ x, ((F * L * g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
              x 0 = (embedMat ![0, i1] (rot2Mat (-1) 0) *ᵥ colh) x := fun x ↦ by
            simp [h, F, givensGL, embedGL, rot2GL, mul_assoc, Matrix.mul_apply, Matrix.mulVec,
              dotProduct, colh]
          obtain ⟨hFm, hFout⟩ := embedMat_mulVec (fin_pair_inj h01) (rot2Mat (-1) 0) colh
          rw [hmv a]; by_cases ha0 : a = 0
          · subst ha0; have h0 := hFm 0; simp only [Matrix.cons_val_zero] at h0
            rw [h0]; simp [rot2Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, colh, hneg]
          · rw [ite_eq_right (fun heq ↦ ha0 heq)]; by_cases ha1 : a = i1
            · subst ha1; have h1 := hFm 1
              simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
              rw [h1]; simp [rot2Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, colh,
                hh_col i1 h01.symm]
            · rw [hFout a (fun r ↦ by fin_cases r <;> simp [Ne.symm ha0, Ne.symm ha1])]
              exact hh_col a ha0
    obtain ⟨L', hL'H, hL'col⟩ := hex_pos
    obtain ⟨h', hh'so, hh'eq⟩ := exists_embedGL_eq_of_col_eq_single Fin.succ (Fin.succ_injective n)
      Fin.succ_ne_zero
      (fun x ↦ if hx : x = 0 then Or.inl hx else Or.inr ⟨x.pred hx, Fin.succ_pred x hx⟩)
      (fun _ ↦ one_ne_zero) ((specialOrthogonalDiag _).mul_mem (hH_so hL'H) hg) hL'col
    have hh'H : embedGL (Fin.succ_injective n) h' ∈ H := by
      have hmap : Subgroup.map (embedGL (Fin.succ_injective n))
          (Subgroup.closure
            (⋃ (i : Fin n) (j : Fin n) (hij : i ≠ j), Set.range (givensRatGL hij))) ≤ H := by
        rw [MonoidHom.map_closure, Subgroup.closure_le]
        rintro _ ⟨_, hx, rfl⟩
        rcases Set.mem_iUnion.1 hx with ⟨i, hx⟩; rcases Set.mem_iUnion.1 hx with ⟨j, hx⟩
        rcases Set.mem_iUnion.1 hx with ⟨hij, t, rfl⟩
        have hne : i.succ ≠ j.succ := (Fin.succ_injective n).ne hij
        have heq : embedGL (Fin.succ_injective n) (givensRatGL hij t) = givensRatGL hne t := by
          apply Units.ext
          change embedMat Fin.succ (embedMat ![i, j] _) = embedMat ![i.succ, j.succ] _
          rw [embedMat_comp (fin_pair_inj hij) (Fin.succ_injective n)]
          congr 1; ext r; fin_cases r <;> rfl
        rw [heq]; exact Subgroup.subset_closure (Set.mem_iUnion.2 ⟨i.succ, Set.mem_iUnion.2
          ⟨j.succ, Set.mem_iUnion.2 ⟨hne, ⟨t, rfl⟩⟩⟩⟩)
      exact hmap ⟨h', ih hh'so, rfl⟩
    have hg_eq : g = L'⁻¹ * embedGL (Fin.succ_injective n) h' := by rw [hh'eq]; group
    rw [hg_eq]; exact H.mul_mem (H.inv_mem hL'H) hh'H

/-- Generating set of `SO(p, q)(ℝ)` consisting of all same-sign rational Givens rotations and all
mixed-sign rational hyperbolic boosts. -/
private noncomputable def soPQGenSet (p q : ℕ) : Set (GL (Fin (p + q)) ℝ) :=
  (⋃ (i₁ : Fin p) (i₂ : Fin p) (hi : i₁ ≠ i₂),
      Set.range (givensRatGL (fun h ↦ hi (Fin.castAdd_injective p q h)))) ∪
  (⋃ (j₁ : Fin q) (j₂ : Fin q) (hj : j₁ ≠ j₂),
      Set.range (givensRatGL (fun h ↦ hj (Fin.natAdd_injective q p h)))) ∪
  (⋃ (i : Fin p) (j : Fin q), Set.range (boostCurveGL p q i j))

private lemma soPQGenSet_subset_specialOrthogonalPQ (p q : ℕ) :
    soPQGenSet p q ⊆ specialOrthogonalPQ p q := by
  intro g hg; dsimp only [soPQGenSet] at hg
  rcases hg with (hg | hg) | hg
  · rcases Set.mem_iUnion.1 hg with ⟨i₁, hg⟩; rcases Set.mem_iUnion.1 hg with ⟨i₂, hg⟩
    rcases Set.mem_iUnion.1 hg with ⟨hi, t, rfl⟩
    exact givensGL_mem_specialOrthogonalDiag _ (by simp) _
  · rcases Set.mem_iUnion.1 hg with ⟨j₁, hg⟩; rcases Set.mem_iUnion.1 hg with ⟨j₂, hg⟩
    rcases Set.mem_iUnion.1 hg with ⟨hj, t, rfl⟩
    exact givensGL_mem_specialOrthogonalDiag _ (by simp) _
  · rcases Set.mem_iUnion.1 hg with ⟨i, hg⟩; rcases Set.mem_iUnion.1 hg with ⟨j, t, rfl⟩
    exact boostCurveGL_mem_specialOrthogonalPQ p q i j t

private lemma specialOrthogonalPQ_le_closure_soPQGenSet (p q : ℕ) :
    specialOrthogonalPQ p q ≤ Subgroup.closure (soPQGenSet p q) := by
  induction p with
  | zero =>
    intro g hg
    let e0 : Fin (0 + q) ≃ Fin q := finCongr (Nat.zero_add q)
    have hneg : specialOrthogonalDiag (signatureDiagWeights 0 q) =
        specialOrthogonalDiag (fun _ : Fin (0 + q) ↦ (1 : ℝ)) := by
      ext x; simp only [mem_specialOrthogonalDiag_iff]
      have hdiag : Matrix.diagonal (signatureDiagWeights 0 q) =
          -(Matrix.diagonal (fun _ : Fin (0 + q) ↦ (1 : ℝ))) := by
        ext a b; by_cases hab : a = b
        · subst hab; have h1 : a = Fin.natAdd 0 (e0 a) := by ext; simp [e0]
          rw [h1, Matrix.diagonal_apply_eq, Matrix.neg_apply, Matrix.diagonal_apply_eq,
            signatureDiagWeights_natAdd]
        · simp [hab]
      rw [hdiag, Matrix.mul_neg, Matrix.neg_mul, neg_inj]
    refine (Subgroup.closure_mono ?_) (specialOrthogonal_le_closure_givens (0 + q) (hneg ▸ hg))
    intro x hx
    rcases Set.mem_iUnion.1 hx with ⟨a, hx⟩; rcases Set.mem_iUnion.1 hx with ⟨b, hx⟩
    rcases Set.mem_iUnion.1 hx with ⟨hab, t, rfl⟩
    refine Or.inl (Or.inr (Set.mem_iUnion.2 ⟨e0 a, Set.mem_iUnion.2 ⟨e0 b,
      Set.mem_iUnion.2 ⟨e0.injective.ne hab, t, ?_⟩⟩⟩))
    have ha : Fin.natAdd 0 (e0 a) = a := by ext; simp [e0]
    have hb : Fin.natAdd 0 (e0 b) = b := by ext; simp [e0]
    apply Units.ext; change embedMat _ _ = embedMat _ _
    congr 1; ext r; fin_cases r <;> simp [ha, hb]
  | succ p ih =>
    by_cases hq0 : q = 0
    · subst hq0; intro g hg
      have hpos : specialOrthogonalDiag (signatureDiagWeights (p + 1) 0) =
          specialOrthogonalDiag (fun _ : Fin (p + 1 + 0) ↦ (1 : ℝ)) := by
        ext x; simp only [mem_specialOrthogonalDiag_iff]
        have hdiag : Matrix.diagonal (signatureDiagWeights (p + 1) 0) =
            Matrix.diagonal (fun _ : Fin (p + 1 + 0) ↦ (1 : ℝ)) := by
          ext a b; by_cases hab : a = b
          · subst hab; have h1 : a = Fin.castAdd 0 (finCongr (Nat.add_zero _) a) := by ext; simp
            rw [h1, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
              signatureDiagWeights_castAdd]
          · simp [hab]
        rw [hdiag]
      refine (Subgroup.closure_mono ?_)
        (specialOrthogonal_le_closure_givens (p + 1 + 0) (hpos ▸ hg))
      intro x hx
      rcases Set.mem_iUnion.1 hx with ⟨a, hx⟩; rcases Set.mem_iUnion.1 hx with ⟨b, hx⟩
      rcases Set.mem_iUnion.1 hx with ⟨hab, t, rfl⟩
      let e0 : Fin (p + 1 + 0) ≃ Fin (p + 1) := finCongr (Nat.add_zero _)
      refine Or.inl (Or.inl (Set.mem_iUnion.2 ⟨e0 a, Set.mem_iUnion.2 ⟨e0 b,
        Set.mem_iUnion.2 ⟨e0.injective.ne hab, t, ?_⟩⟩⟩))
      apply Units.ext; change embedMat _ _ = embedMat _ _
      congr 1
    · have hqpos : 1 ≤ q := Nat.pos_of_ne_zero hq0
      intro g hg
      let H := Subgroup.closure (soPQGenSet (p + 1) q)
      have hH_so : H ≤ specialOrthogonalPQ (p + 1) q :=
        (Subgroup.closure_le _).2 (soPQGenSet_subset_specialOrthogonalPQ (p + 1) q)
      let i0 : Fin (p + 1) := 0; let j0 : Fin q := ⟨0, hqpos⟩
      let p0 : Fin (p + 1 + q) := Fin.castAdd q i0
      let v : Fin (p + 1 + q) → ℝ := fun a ↦ (g : Matrix (Fin (p + 1 + q)) (Fin (p + 1 + q)) ℝ) a p0
      obtain ⟨L₁, hL₁0, hL₁z, _⟩ := exists_givens_reduce_block (Nat.succ_pos p)
        (Fin.castAdd q) (Fin.castAdd_injective (p + 1) q) v
      have hL₁H : L₁ ∈ H := (Subgroup.closure_mono fun x hx ↦ by
        rcases Set.mem_iUnion.1 hx with ⟨i, hx⟩; rcases Set.mem_iUnion.1 hx with ⟨hi, hx⟩
        exact Or.inl (Or.inl (Set.mem_iUnion.2 ⟨i0, Set.mem_iUnion.2 ⟨i,
          Set.mem_iUnion.2 ⟨hi, hx⟩⟩⟩))) hL₁0
      let v₁ : Fin (p + 1 + q) → ℝ := (L₁ : Matrix (Fin (p + 1 + q)) (Fin (p + 1 + q)) ℝ) *ᵥ v
      obtain ⟨L₂, hL₂0, hL₂z, hL₂out⟩ := exists_givens_reduce_block hqpos
        (Fin.natAdd (p + 1)) (Fin.natAdd_injective q (p + 1)) v₁
      have hL₂H : L₂ ∈ H := (Subgroup.closure_mono fun x hx ↦ by
        rcases Set.mem_iUnion.1 hx with ⟨j, hx⟩; rcases Set.mem_iUnion.1 hx with ⟨hj, hx⟩
        exact Or.inl (Or.inr (Set.mem_iUnion.2 ⟨j0, Set.mem_iUnion.2 ⟨j,
          Set.mem_iUnion.2 ⟨hj, hx⟩⟩⟩))) hL₂0
      let h := L₂ * L₁ * g
      have hh_so : h ∈ specialOrthogonalPQ (p + 1) q :=
        (specialOrthogonalPQ (p + 1) q).mul_mem
          ((specialOrthogonalPQ (p + 1) q).mul_mem (hH_so hL₂H) (hH_so hL₁H)) hg
      have hh_col_eq : ∀ a, (h : Matrix (Fin (p + 1 + q)) (Fin (p + 1 + q)) ℝ) a p0 =
          ((L₂ : Matrix (Fin (p + 1 + q)) (Fin (p + 1 + q)) ℝ) *ᵥ v₁) a := fun a ↦ by
        have hv : v = (g : Matrix (Fin (p + 1 + q)) (Fin (p + 1 + q)) ℝ) *ᵥ Pi.single p0 1 := by
          ext x; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single p0]
          · simp [v]
          · intro r _ hr; simp [Pi.single_eq_of_ne hr]
          · intro hm; exact absurd (Finset.mem_univ p0) hm
        have hmul : ((L₂ : Matrix (Fin (p + 1 + q)) (Fin (p + 1 + q)) ℝ) *ᵥ v₁) =
            (h : Matrix (Fin (p + 1 + q)) (Fin (p + 1 + q)) ℝ) *ᵥ Pi.single p0 1 := by
          dsimp only [v₁, h]
          rw [hv, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
          rfl
        rw [hmul, Matrix.mulVec, dotProduct, Finset.sum_eq_single p0]
        · simp
        · intro r _ hr; simp [Pi.single_eq_of_ne hr]
        · intro hm; exact absurd (Finset.mem_univ p0) hm
      have hh_pos_z : ∀ i : Fin (p + 1), i ≠ i0 →
          (h : Matrix (Fin (p + 1 + q)) (Fin (p + 1 + q)) ℝ) (Fin.castAdd q i) p0 = 0 :=
        fun i hi ↦ by
        rw [hh_col_eq, hL₂out (Fin.castAdd q i) (fun j ↦ castAdd_ne_natAdd i j)]
        exact hL₁z i (Nat.pos_of_ne_zero fun hv ↦ hi (Fin.ext hv))
      have hh_neg_z : ∀ j : Fin q, j ≠ j0 →
          (h : Matrix (Fin (p + 1 + q)) (Fin (p + 1 + q)) ℝ) (Fin.natAdd (p + 1) j) p0 = 0 :=
        fun j hj ↦ by
          rw [hh_col_eq]; exact hL₂z j (Nat.pos_of_ne_zero fun hv ↦ hj (Fin.ext hv))
      let a0 : ℝ := (h : Matrix (Fin (p + 1 + q)) (Fin (p + 1 + q)) ℝ) p0 p0
      let b0 : ℝ := (h : Matrix (Fin (p + 1 + q)) (Fin (p + 1 + q)) ℝ) (Fin.natAdd (p + 1) j0) p0
      have hab : a0 ^ 2 - b0 ^ 2 = 1 := by
        have h00 := congrArg (fun M : Matrix (Fin (p + 1 + q)) (Fin (p + 1 + q)) ℝ ↦ M p0 p0)
          (mem_specialOrthogonalPQ_iff.1 hh_so).1
        rw [Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_add] at h00
        have hs1 : ∑ i : Fin (p + 1),
            (h : Matrix (Fin (p + 1 + q)) (Fin (p + 1 + q)) ℝ) (Fin.castAdd q i) p0 *
              (signatureDiagWeights (p + 1) q (Fin.castAdd q i) *
                (h : Matrix (Fin (p + 1 + q)) (Fin (p + 1 + q)) ℝ) (Fin.castAdd q i) p0) =
            a0 ^ 2 := by
          rw [Finset.sum_eq_single i0]
          · simp [a0, p0, sq]
          · intro i _ hi; simp [hh_pos_z i hi]
          · intro hm; exact absurd (Finset.mem_univ i0) hm
        have hs2 : ∑ j : Fin q,
            (h : Matrix (Fin (p + 1 + q)) (Fin (p + 1 + q)) ℝ) (Fin.natAdd (p + 1) j) p0 *
              (signatureDiagWeights (p + 1) q (Fin.natAdd (p + 1) j) *
                (h : Matrix (Fin (p + 1 + q)) (Fin (p + 1 + q)) ℝ) (Fin.natAdd (p + 1) j) p0) =
            -b0 ^ 2 := by
          rw [Finset.sum_eq_single j0]
          · simp [b0, sq]
          · intro j _ hj; simp [hh_neg_z j hj]
          · intro hm; exact absurd (Finset.mem_univ j0) hm
        simp_rw [Matrix.diagonal_mul, Matrix.transpose_apply] at h00
        rw [hs1, hs2, Matrix.diagonal_apply_eq, signatureDiagWeights_castAdd] at h00
        linarith
      obtain ⟨t, ht⟩ := exists_boostCurveGL_eq_boost (show a0 ^ 2 - (-b0) ^ 2 = 1 by linarith [hab])
      let B := boostCurveGL (p + 1) q i0 j0 t
      have hBH : B ∈ H := Subgroup.subset_closure
        (Or.inr (Set.mem_iUnion.2 ⟨i0, Set.mem_iUnion.2 ⟨j0, ⟨t, rfl⟩⟩⟩))
      let L' := B * L₂ * L₁
      have hL'H : L' ∈ H := H.mul_mem (H.mul_mem hBH hL₂H) hL₁H
      have hL'col : ∀ x : Fin (p + 1 + q),
          ((L' * g : GL (Fin (p + 1 + q)) ℝ) : Matrix (Fin (p + 1 + q)) (Fin (p + 1 + q)) ℝ)
            x p0 = if x = p0 then 1 else 0 := by
        intro x
        let colh : Fin (p + 1 + q) → ℝ := fun y ↦
          (h : Matrix (Fin (p + 1 + q)) (Fin (p + 1 + q)) ℝ) y p0
        have hmv : ((L' * g : GL (Fin (p + 1 + q)) ℝ) :
              Matrix (Fin (p + 1 + q)) (Fin (p + 1 + q)) ℝ) x p0 =
            (embedMat ![p0, Fin.natAdd (p + 1) j0] (boost2GL t) *ᵥ colh) x := by
          simp [L', h, B, boostCurveGL, embedGL, p0, mul_assoc, Matrix.mul_apply, Matrix.mulVec,
            dotProduct, colh]
        obtain ⟨hBm, hBout⟩ := embedMat_mulVec (fin_pair_inj (castAdd_ne_natAdd i0 j0))
          (boost2GL t : Matrix (Fin 2) (Fin 2) ℝ) colh
        rw [hmv]; by_cases hx0 : x = p0
        · subst hx0; have h0 := hBm 0; simp only [Matrix.cons_val_zero] at h0
          rw [h0, ht]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, colh, a0, b0, p0]
          linarith [hab]
        · rw [ite_eq_right (fun heq ↦ hx0 heq)]
          by_cases hx1 : x = Fin.natAdd (p + 1) j0
          · subst hx1; have h1 := hBm 1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
            rw [h1, ht]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, colh, a0, b0, p0]; ring
          · rw [hBout x (fun r ↦ by fin_cases r <;> simp [p0, Ne.symm hx0, Ne.symm hx1])]
            revert hx0 hx1
            refine Fin.addCases (fun i hx0 _ ↦ ?_) (fun j _ hx1 ↦ ?_) x
            · exact hh_pos_z i (fun hi ↦ hx0 (hi ▸ rfl))
            · exact hh_neg_z j (fun hj ↦ hx1 (hj ▸ rfl))
      let ksub : Fin (p + q) → Fin (p + 1 + q) :=
        Fin.addCases (fun i ↦ Fin.castAdd q i.succ) (fun j ↦ Fin.natAdd (p + 1) j)
      have hksub_inj : Function.Injective ksub := by
        intro x y
        refine Fin.addCases (fun ix ↦ ?_) (fun jx ↦ ?_) x <;>
          refine Fin.addCases (fun iy ↦ ?_) (fun jy ↦ ?_) y <;>
          intro hxy <;>
          simp only [ksub, Fin.addCases_left, Fin.addCases_right] at hxy
        · exact congrArg (Fin.castAdd q) (Fin.succ_injective p (Fin.castAdd_injective _ _ hxy))
        · exact absurd hxy (castAdd_ne_natAdd _ _)
        · exact absurd hxy.symm (castAdd_ne_natAdd _ _)
        · exact congrArg (Fin.natAdd p) (Fin.natAdd_injective _ _ hxy)
      have hksub_ne : ∀ y, ksub y ≠ p0 := Fin.addCases
        (fun i h ↦ by
          simp only [ksub, Fin.addCases_left] at h
          exact Fin.succ_ne_zero i (Fin.castAdd_injective _ _ h))
        (fun j h ↦ by
          simp only [ksub, Fin.addCases_right] at h
          exact (castAdd_ne_natAdd i0 j).symm h)
      have hksub_cov : ∀ x, x = p0 ∨ ∃ y, ksub y = x := Fin.addCases
        (fun i ↦ if hi : i = 0 then Or.inl (hi ▸ rfl)
          else Or.inr ⟨Fin.castAdd q (i.pred hi), by simp [ksub]⟩)
        (fun j ↦ Or.inr ⟨Fin.natAdd p j, by simp [ksub]⟩)
      have hksub_weights : signatureDiagWeights (p + 1) q ∘ ksub = signatureDiagWeights p q := by
        ext x; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) x <;> simp [ksub]
      have hw_nz : ∀ x, signatureDiagWeights (p + 1) q x ≠ 0 :=
        Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)
      obtain ⟨h', hh'so, hh'eq⟩ := exists_embedGL_eq_of_col_eq_single ksub hksub_inj hksub_ne
        hksub_cov hw_nz ((specialOrthogonalPQ (p + 1) q).mul_mem (hH_so hL'H) hg) hL'col
      rw [hksub_weights] at hh'so
      have hh'H : embedGL hksub_inj h' ∈ H := by
        have hmap : Subgroup.map (embedGL hksub_inj) (Subgroup.closure (soPQGenSet p q)) ≤ H := by
          rw [MonoidHom.map_closure, Subgroup.closure_le]
          rintro _ ⟨x, hx, rfl⟩; dsimp only [soPQGenSet] at hx
          rcases hx with (hx | hx) | hx
          · rcases Set.mem_iUnion.1 hx with ⟨i₁, hx⟩; rcases Set.mem_iUnion.1 hx with ⟨i₂, hx⟩
            rcases Set.mem_iUnion.1 hx with ⟨hi, t, rfl⟩
            have hne : i₁.succ ≠ i₂.succ := (Fin.succ_injective p).ne hi
            have heq :
                embedGL hksub_inj (givensRatGL (fun h ↦ hi (Fin.castAdd_injective p q h)) t) =
                  givensRatGL (fun h ↦ hne (Fin.castAdd_injective (p + 1) q h)) t := by
              apply Units.ext
              change embedMat ksub (embedMat _ _) = embedMat _ _
              rw [embedMat_comp (fin_pair_inj (fun h ↦ hi (Fin.castAdd_injective p q h))) hksub_inj]
              congr 1; ext r; fin_cases r <;> simp [ksub]
            rw [heq]; exact Subgroup.subset_closure (Or.inl (Or.inl
              (Set.mem_iUnion.2 ⟨i₁.succ, Set.mem_iUnion.2 ⟨i₂.succ,
                Set.mem_iUnion.2 ⟨hne, ⟨t, rfl⟩⟩⟩⟩)))
          · rcases Set.mem_iUnion.1 hx with ⟨j₁, hx⟩; rcases Set.mem_iUnion.1 hx with ⟨j₂, hx⟩
            rcases Set.mem_iUnion.1 hx with ⟨hj, t, rfl⟩
            have heq : embedGL hksub_inj (givensRatGL (fun h ↦ hj (Fin.natAdd_injective q p h)) t) =
                givensRatGL (fun h ↦ hj (Fin.natAdd_injective q (p + 1) h)) t := by
              apply Units.ext
              change embedMat ksub (embedMat _ _) = embedMat _ _
              rw [embedMat_comp (fin_pair_inj (fun h ↦ hj (Fin.natAdd_injective q p h))) hksub_inj]
              congr 1; ext r; fin_cases r <;> simp [ksub]
            rw [heq]; exact Subgroup.subset_closure (Or.inl (Or.inr
              (Set.mem_iUnion.2 ⟨j₁, Set.mem_iUnion.2 ⟨j₂,
                Set.mem_iUnion.2 ⟨hj, ⟨t, rfl⟩⟩⟩⟩)))
          · rcases Set.mem_iUnion.1 hx with ⟨i, hx⟩; rcases Set.mem_iUnion.1 hx with ⟨j, t, rfl⟩
            have heq : embedGL hksub_inj (boostCurveGL p q i j t) =
                boostCurveGL (p + 1) q i.succ j t := by
              apply Units.ext
              change embedMat ksub (embedMat _ _) = embedMat _ _
              rw [embedMat_comp (fin_pair_inj (castAdd_ne_natAdd i j)) hksub_inj]
              congr 1; ext r; fin_cases r <;> simp [ksub]
            rw [heq]; exact Subgroup.subset_closure (Or.inr
              (Set.mem_iUnion.2 ⟨i.succ, Set.mem_iUnion.2 ⟨j, ⟨t, rfl⟩⟩⟩))
        exact hmap ⟨h', ih hh'so, rfl⟩
      have hg_eq : g = L'⁻¹ * embedGL hksub_inj h' := by rw [hh'eq]; group
      rw [hg_eq]; exact H.mul_mem (H.inv_mem hL'H) hh'H

end ColumnReduction

/-! ## Zariski Connectedness of `SO(p, q)` and `SO(Q_{μ,ν})` -/

section Connectedness

/-- The standard indefinite special orthogonal group `SO(p, q)(ℝ)` is Zariski connected in
`Matrix (Fin (p + q)) (Fin (p + q)) ℝ` for all `p, q : ℕ`. -/
theorem isZariskiConnected_specialOrthogonalPQ {p q : ℕ} :
    IsZariskiConnected (glMatrixSet (specialOrthogonalPQ p q)) := by
  let ι :=
    {x : Fin p × Fin p // x.1 ≠ x.2} ⊕
    {y : Fin q × Fin q // y.1 ≠ y.2} ⊕
    (Fin p × Fin q)
  let C : ι → Set (GL (Fin (p + q)) ℝ) := fun α ↦ match α with
    | Sum.inl ⟨⟨i₁, i₂⟩, hi⟩ =>
        Set.range (givensRatGL (fun h ↦ hi (Fin.castAdd_injective p q h)))
    | Sum.inr (Sum.inl ⟨⟨j₁, j₂⟩, hj⟩) =>
        Set.range (givensRatGL (fun h ↦ hj (Fin.natAdd_injective q p h)))
    | Sum.inr (Sum.inr ⟨i, j⟩) => Set.range (boostCurveGL p q i j)
  refine isZariskiConnected_of_generated C ?_ ?_ ?_ ?_
  · rintro (⟨⟨i₁, i₂⟩, hi⟩ | ⟨⟨j₁, j₂⟩, hj⟩ | ⟨i, j⟩)
    · exact ⟨0, givensRatGL_zero _⟩
    · exact ⟨0, givensRatGL_zero _⟩
    · exact ⟨1, boostCurveGL_one p q i j⟩
  · rintro (⟨⟨i₁, i₂⟩, hi⟩ | ⟨⟨j₁, j₂⟩, hj⟩ | ⟨i, j⟩) _ ⟨t, rfl⟩
    · exact givensGL_mem_specialOrthogonalDiag _ (by simp) _
    · exact givensGL_mem_specialOrthogonalDiag _ (by simp) _
    · exact boostCurveGL_mem_specialOrthogonalPQ p q i j t
  · rintro (⟨⟨i₁, i₂⟩, hi⟩ | ⟨⟨j₁, j₂⟩, hj⟩ | ⟨i, j⟩)
    · have him : ((↑) : GL (Fin (p + q)) ℝ → Matrix (Fin (p + q)) (Fin (p + q)) ℝ) ''
          Set.range (givensRatGL (fun h ↦ hi (Fin.castAdd_injective p q h))) =
          embedMat ![Fin.castAdd q i₁, Fin.castAdd q i₂] ''
            Set.range (fun t : ℝ ↦ rot2Mat (ratCos t) (ratSin t)) := by
        ext M; simp [givensRatGL, givensGL, embedGL, rot2GL]
      rw [show C (Sum.inl ⟨(i₁, i₂), hi⟩) = _ from rfl, him]
      exact (isPolyMatrixMap_embedMat (fin_pair_inj (fun h ↦ hi (Fin.castAdd_injective p q h))))
        |>.isZariskiConnected_image isZariskiConnected_rot2Rat
    · have him : ((↑) : GL (Fin (p + q)) ℝ → Matrix (Fin (p + q)) (Fin (p + q)) ℝ) ''
          Set.range (givensRatGL (fun h ↦ hj (Fin.natAdd_injective q p h))) =
          embedMat ![Fin.natAdd p j₁, Fin.natAdd p j₂] ''
            Set.range (fun t : ℝ ↦ rot2Mat (ratCos t) (ratSin t)) := by
        ext M; simp [givensRatGL, givensGL, embedGL, rot2GL]
      rw [show C (Sum.inr (Sum.inl ⟨(j₁, j₂), hj⟩)) = _ from rfl, him]
      exact (isPolyMatrixMap_embedMat (fin_pair_inj (fun h ↦ hj (Fin.natAdd_injective q p h))))
        |>.isZariskiConnected_image isZariskiConnected_rot2Rat
    · have him : ((↑) : GL (Fin (p + q)) ℝ → Matrix (Fin (p + q)) (Fin (p + q)) ℝ) ''
          Set.range (boostCurveGL p q i j) =
          embedMat ![Fin.castAdd q i, Fin.natAdd p j] ''
            Set.range (fun t : ℝˣ ↦ (boost2GL t : Matrix (Fin 2) (Fin 2) ℝ)) := by
        ext M; simp [boostCurveGL, embedGL]
      rw [show C (Sum.inr (Sum.inr (i, j))) = _ from rfl, him]
      exact (isPolyMatrixMap_embedMat (fin_pair_inj (castAdd_ne_natAdd i j)))
        |>.isZariskiConnected_image isZariskiConnected_boost2Curve
  · refine (specialOrthogonalPQ_le_closure_soPQGenSet p q).trans (Subgroup.closure_mono ?_)
    intro g hg; dsimp only [soPQGenSet] at hg
    rcases hg with (hg | hg) | hg
    · rcases Set.mem_iUnion.1 hg with ⟨i₁, hg⟩; rcases Set.mem_iUnion.1 hg with ⟨i₂, hg⟩
      rcases Set.mem_iUnion.1 hg with ⟨hi, hx⟩
      exact Set.mem_iUnion.2 ⟨Sum.inl ⟨⟨i₁, i₂⟩, hi⟩, hx⟩
    · rcases Set.mem_iUnion.1 hg with ⟨j₁, hg⟩; rcases Set.mem_iUnion.1 hg with ⟨j₂, hg⟩
      rcases Set.mem_iUnion.1 hg with ⟨hj, hx⟩
      exact Set.mem_iUnion.2 ⟨Sum.inr (Sum.inl ⟨⟨j₁, j₂⟩, hj⟩), hx⟩
    · rcases Set.mem_iUnion.1 hg with ⟨i, hg⟩; rcases Set.mem_iUnion.1 hg with ⟨j, hx⟩
      exact Set.mem_iUnion.2 ⟨Sum.inr (Sum.inr ⟨i, j⟩), hx⟩

private lemma map_conj_specialOrthogonalIndefinite {p q : ℕ} {μ : Fin p → ℝ} {ν : Fin q → ℝ}
    (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j) :
    (specialOrthogonalIndefinite μ ν).map
        (MulAut.conj (indefiniteScaleGL μ ν hμ hν)).toMonoidHom =
      specialOrthogonalPQ p q := by
  let S := indefiniteScaleGL μ ν hμ hν
  ext g; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨fun ⟨a, ha, hEq⟩ ↦ hEq ▸ (specialOrthogonalIndefinite_conj hμ hν a).1 ha, fun hg ↦ ?_⟩
  have hconj : S * (S⁻¹ * g * S) * S⁻¹ = g := by group
  exact ⟨S⁻¹ * g * S, (specialOrthogonalIndefinite_conj hμ hν _).2 (hconj.symm ▸ hg), hconj⟩

/-- Every positive-weighted diagonal indefinite special orthogonal group `SO(Q_{μ,ν})(ℝ)` is
Zariski connected in `Matrix (Fin (p + q)) (Fin (p + q)) ℝ`. -/
theorem isZariskiConnected_specialOrthogonalIndefinite {p q : ℕ} {μ : Fin p → ℝ} {ν : Fin q → ℝ}
    (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j) :
    IsZariskiConnected (glMatrixSet (specialOrthogonalIndefinite μ ν)) := by
  rw [← isZariskiConnected_conj (indefiniteScaleGL μ ν hμ hν),
    map_conj_specialOrthogonalIndefinite hμ hν]
  exact isZariskiConnected_specialOrthogonalPQ

end Connectedness

/-! ## Absence of Compact Factors via Embedded `SL(2, ℝ)` Spin Homomorphisms -/

section NoCompactFactors

open scoped Matrix.Norms.Elementwise

private noncomputable def spinMat3 (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let a := A 0 0; let b := A 0 1; let c := A 1 0; let d := A 1 1
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then (a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2) / 2
    else if i = 0 ∧ j = 1 then a * b - c * d
    else if i = 0 ∧ j = 2 then (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) / 2
    else if i = 1 ∧ j = 0 then a * c - b * d
    else if i = 1 ∧ j = 1 then a * d + b * c
    else if i = 1 ∧ j = 2 then a * c + b * d
    else if i = 2 ∧ j = 0 then (a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2) / 2
    else if i = 2 ∧ j = 1 then a * b + c * d
    else (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) / 2

private lemma spinMat3_one : spinMat3 (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [spinMat3]

private lemma spinMat3_mul (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    spinMat3 (A * B) = spinMat3 A * spinMat3 B := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [spinMat3, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;> ring

private lemma isPolyMatrixMap_spinMat3 : IsPolyMatrixMap spinMat3 := by
  let x00 : MvPolynomial (Fin 2 × Fin 2) ℝ := X (0, 0)
  let x01 : MvPolynomial (Fin 2 × Fin 2) ℝ := X (0, 1)
  let x10 : MvPolynomial (Fin 2 × Fin 2) ℝ := X (1, 0)
  let x11 : MvPolynomial (Fin 2 × Fin 2) ℝ := X (1, 1)
  refine ⟨fun i j ↦
    if i = 0 ∧ j = 0 then C (1 / 2 : ℝ) * (x00 ^ 2 - x01 ^ 2 - x10 ^ 2 + x11 ^ 2)
    else if i = 0 ∧ j = 1 then x00 * x01 - x10 * x11
    else if i = 0 ∧ j = 2 then C (1 / 2 : ℝ) * (x00 ^ 2 + x01 ^ 2 - x10 ^ 2 - x11 ^ 2)
    else if i = 1 ∧ j = 0 then x00 * x10 - x01 * x11
    else if i = 1 ∧ j = 1 then x00 * x11 + x01 * x10
    else if i = 1 ∧ j = 2 then x00 * x10 + x01 * x11
    else if i = 2 ∧ j = 0 then C (1 / 2 : ℝ) * (x00 ^ 2 - x01 ^ 2 + x10 ^ 2 - x11 ^ 2)
    else if i = 2 ∧ j = 1 then x00 * x01 + x10 * x11
    else C (1 / 2 : ℝ) * (x00 ^ 2 + x01 ^ 2 + x10 ^ 2 + x11 ^ 2), fun A i j ↦ ?_⟩
  fin_cases i <;> fin_cases j <;> simp [spinMat3, x00, x01, x10, x11] <;> ring

private lemma spinMat3_orth {A : Matrix (Fin 2) (Fin 2) ℝ} (hdet : A.det = 1) :
    (spinMat3 A)ᵀ * Matrix.diagonal (signatureDiagWeights 2 1) * spinMat3 A =
      Matrix.diagonal (signatureDiagWeights 2 1) := by
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  have hsq : (A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 2 = 1 := by rw [hd]; norm_num
  have hw0 : signatureDiagWeights 2 1 0 = 1 := signatureDiagWeights_castAdd 2 1 0
  have hw1 : signatureDiagWeights 2 1 1 = 1 := signatureDiagWeights_castAdd 2 1 1
  have hw2 : signatureDiagWeights 2 1 2 = -1 := signatureDiagWeights_natAdd 2 1 0
  rw [Matrix.mul_assoc]; ext i j; fin_cases i <;> fin_cases j <;> (
    simp only [Nat.reduceAdd, spinMat3, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, Matrix.of_apply, Matrix.diagonal_apply, Fin.isValue, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, Fin.reduceEq, Fin.zero_eq_one_iff, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one, and_true, and_false, ↓reduceIte, mul_ite, ite_mul, zero_mul, hw0, hw1,
      hw2]
    first | ring1 | linear_combination hsq | linear_combination -hsq)

private lemma spinMat3_det {A : Matrix (Fin 2) (Fin 2) ℝ} (hdet : A.det = 1) :
    (spinMat3 A).det = 1 := by
  have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  have hcube : (A 0 0 * A 1 1 - A 0 1 * A 1 0) ^ 3 = 1 := by rw [hd]; norm_num
  rw [Matrix.det_fin_three]; simp only [spinMat3, Matrix.of_apply, Fin.isValue, true_and,
    false_and, ite_true, ite_false, Fin.reduceEq]
  linear_combination hcube

private noncomputable def embedSpinHom {N : ℕ} {k : Fin 3 → Fin N} (hk : Function.Injective k) :
    slTwoSubgroup →* GL (Fin N) ℝ where
  toFun g :=
    { val := embedMat k (spinMat3 g.1)
      inv := embedMat k (spinMat3 ((g.1⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ))
      val_inv := by
        rw [← embedMat_mul hk, ← spinMat3_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
          spinMat3_one, embedMat_one hk]
      inv_val := by
        rw [← embedMat_mul hk, ← spinMat3_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          spinMat3_one, embedMat_one hk] }
  map_one' := Units.ext (by simp [spinMat3_one, embedMat_one hk])
  map_mul' a b := Units.ext (by simp [spinMat3_mul, embedMat_mul hk])

private lemma isPolyGroupHom_embedSpinHom {N : ℕ} {k : Fin 3 → Fin N}
    (hk : Function.Injective k) : IsPolyGroupHom (embedSpinHom hk) :=
  ⟨embedMat k ∘ spinMat3, (isPolyMatrixMap_embedMat hk).comp isPolyMatrixMap_spinMat3,
    fun _ ↦ rfl⟩

private lemma embedSpinHom_mem_specialOrthogonalPQ {p q : ℕ} {k : Fin 3 → Fin (p + q)}
    (hk : Function.Injective k) (ε : ℝ)
    (hw : ∀ i : Fin 3, signatureDiagWeights p q (k i) = ε * signatureDiagWeights 2 1 i)
    (g : slTwoSubgroup) : embedSpinHom hk g ∈ specialOrthogonalPQ p q := by
  have hdetg : (g.1 : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    obtain ⟨s, hs⟩ := g.2; have : (g.1 : Matrix (Fin 2) (Fin 2) ℝ) = s.1 := by rw [← hs]; rfl
    rw [this]; exact s.2
  rw [mem_specialOrthogonalPQ_iff]
  refine ⟨embedMat_orth hk (signatureDiagWeights p q) (spinMat3 g.1) ?_, ?_⟩
  · have hdiag : Matrix.diagonal (signatureDiagWeights p q ∘ k) =
        ε • Matrix.diagonal (signatureDiagWeights 2 1) := by
      ext i j; by_cases h : i = j <;> simp [h, hw]
    rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, spinMat3_orth hdetg]
  · change (embedMat k (spinMat3 g.1)).det = 1
    rw [embedMat_det hk, spinMat3_det hdetg]

private lemma exists_slTwo_embedSpinHom_eq_givensRatGL {N : ℕ} {k : Fin 3 → Fin N}
    (hk : Function.Injective k) (t : ℝ) :
    ∃ g : slTwoSubgroup,
      embedSpinHom hk g = givensRatGL (hk.ne (by decide : (0 : Fin 3) ≠ 1)) t := by
  let r : ℝ := Real.sqrt (1 + t ^ 2)
  have hrpos : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  let u : ℝ := 1 / r; let v : ℝ := -t / r
  have huv : u ^ 2 + v ^ 2 = 1 := by dsimp only [u, v]; field_simp [hrpos.ne']; linarith [hr2]
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then u else if i = 0 ∧ j = 1 then v
    else if i = 1 ∧ j = 0 then -v else u
  have hdetA : A.det = 1 := by
    rw [Matrix.det_fin_two]
    simp only [A, Matrix.of_apply, true_and, false_and, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    linear_combination huv
  let gGL : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero A (hdetA ▸ one_ne_zero)
  refine ⟨⟨gGL, ⟨⟨A, hdetA⟩, Units.ext rfl⟩⟩, Units.ext ?_⟩
  have hspin : spinMat3 A = embedMat ![0, 1] (rot2Mat (ratCos t) (ratSin t)) := by
    ext i j; rw [embedMat_pair_apply (by decide : (0 : Fin 3) ≠ 1)]
    fin_cases i <;> fin_cases j <;>
      simp [spinMat3, A, rot2Mat, ratCos, ratSin, u, v] <;>
      field_simp [hrpos.ne', (by positivity : 1 + t ^ 2 ≠ 0)] <;>
      rw [hr2] <;> ring
  change embedMat k (spinMat3 A) = embedMat ![k 0, k 1] (rot2Mat (ratCos t) (ratSin t))
  rw [hspin, embedMat_comp (fin_pair_inj (by decide)) hk]
  congr 1; ext a; fin_cases a <;> rfl

private lemma exists_slTwo_embedSpinHom_eq_boost_pos {N : ℕ} {k : Fin 3 → Fin N}
    (hk : Function.Injective k) {t : ℝ} (ht : 0 < t) :
    ∃ g : slTwoSubgroup,
      (embedSpinHom hk g : Matrix (Fin N) (Fin N) ℝ) = embedMat ![k 0, k 2] (boost2Mat t) := by
  let r : ℝ := Real.sqrt t
  have hrpos : 0 < r := Real.sqrt_pos.2 ht
  have hr2 : r ^ 2 = t := Real.sq_sqrt ht.le
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![r, r⁻¹]
  have hdetA : A.det = 1 := by simp [A, hrpos.ne']
  let gGL : GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.mkOfDetNeZero A (hdetA ▸ one_ne_zero)
  refine ⟨⟨gGL, ⟨⟨A, hdetA⟩, Units.ext rfl⟩⟩, ?_⟩
  have hspin : spinMat3 A = embedMat ![0, 2] (boost2Mat t) := by
    ext i j; rw [embedMat_pair_apply (by decide : (0 : Fin 3) ≠ 2)]
    fin_cases i <;> fin_cases j <;> simp [spinMat3, A, boost2Mat] <;>
      field_simp [hrpos.ne', ht.ne'] <;>
      rw [show r ^ 4 = (r ^ 2) ^ 2 by ring, hr2] <;> ring
  change embedMat k (spinMat3 A) = embedMat ![k 0, k 2] (boost2Mat t)
  rw [hspin, embedMat_comp (fin_pair_inj (by decide)) hk]
  congr 1; ext a; fin_cases a <;> rfl

private lemma embedMat_boost2Mat_swap {N : ℕ} {i j : Fin N} (hij : i ≠ j) (t : ℝ) :
    embedMat ![j, i] (boost2Mat t) = embedMat ![i, j] (boost2Mat t) := by
  ext a b
  rw [embedMat_pair_apply hij.symm, embedMat_pair_apply hij]
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hbj : b = j <;>
    simp [hai, haj, hbi, hbj, hij, hij.symm, boost2Mat]

private lemma exists_other_fin {n : ℕ} (hn : 2 ≤ n) (a : Fin n) : ∃ b : Fin n, a ≠ b := by
  by_cases h : a = ⟨0, by omega⟩
  · exact ⟨⟨1, by omega⟩, fun heq ↦ by have := congrArg Fin.val (h.symm.trans heq); simp at this⟩
  · exact ⟨⟨0, by omega⟩, h⟩

/-- For `1 ≤ p`, `1 ≤ q`, and `3 ≤ p + q`, the standard indefinite special orthogonal group
`SO(p, q)(ℝ)` has no compact algebraic factors. -/
theorem hasNoCompactFactors_specialOrthogonalPQ {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : 3 ≤ p + q) : HasNoCompactFactors (specialOrthogonalPQ p q) := by
  rw [hasNoCompactFactors_def]; intro r ρ hρ hbdd g
  have hkill_triple : ∀ {k : Fin 3 → Fin (p + q)} (hk : Function.Injective k) (ε : ℝ)
      (hw : ∀ i : Fin 3, signatureDiagWeights p q (k i) = ε * signatureDiagWeights 2 1 i)
      (s : slTwoSubgroup),
        ρ ⟨embedSpinHom hk s, embedSpinHom_mem_specialOrthogonalPQ hk ε hw s⟩ = 1 := by
    intro k hk ε hw s
    let ψ : slTwoSubgroup →* GL (Fin r) ℝ :=
      ρ.comp ((embedSpinHom hk).codRestrict (specialOrthogonalPQ p q)
        (embedSpinHom_mem_specialOrthogonalPQ hk ε hw))
    have hψ_poly : IsPolyGroupHom ψ :=
      hρ.comp (isPolyGroupHom_embedSpinHom hk) (embedSpinHom_mem_specialOrthogonalPQ hk ε hw)
    have hψ_bdd : Bornology.IsBounded (Set.range fun x : slTwoSubgroup ↦
        (ψ x : Matrix (Fin r) (Fin r) ℝ)) :=
      hbdd.subset fun _ ⟨x, hx⟩ ↦ ⟨⟨embedSpinHom hk x,
        embedSpinHom_mem_specialOrthogonalPQ hk ε hw x⟩, hx⟩
    exact hasNoCompactFactors_slTwoSubgroup r ψ hψ_poly hψ_bdd s
  have hw21 : signatureDiagWeights 2 1 0 = 1 ∧ signatureDiagWeights 2 1 1 = 1 ∧
      signatureDiagWeights 2 1 2 = -1 :=
    ⟨signatureDiagWeights_castAdd 2 1 0, signatureDiagWeights_castAdd 2 1 1,
      signatureDiagWeights_natAdd 2 1 0⟩
  have hker : specialOrthogonalPQ p q ≤ ρ.ker.map (specialOrthogonalPQ p q).subtype := by
    refine (specialOrthogonalPQ_le_closure_soPQGenSet p q).trans ((Subgroup.closure_le _).2 ?_)
    intro x hx; dsimp only [soPQGenSet] at hx
    rcases hx with (hx | hx) | hx
    · rcases Set.mem_iUnion.1 hx with ⟨i₁, hx⟩; rcases Set.mem_iUnion.1 hx with ⟨i₂, hx⟩
      rcases Set.mem_iUnion.1 hx with ⟨hi, t, rfl⟩
      let j0 : Fin q := ⟨0, hq⟩
      let k : Fin 3 → Fin (p + q) := ![Fin.castAdd q i₁, Fin.castAdd q i₂, Fin.natAdd p j0]
      have hk : Function.Injective k := fin_triple_inj
        (fun h ↦ hi (Fin.castAdd_injective p q h)) (castAdd_ne_natAdd i₁ j0)
        (castAdd_ne_natAdd i₂ j0)
      have hw : ∀ m : Fin 3, signatureDiagWeights p q (k m) =
          (1 : ℝ) * signatureDiagWeights 2 1 m := fun m ↦ by
        fin_cases m <;> simp [k, hw21.1, hw21.2.1, hw21.2.2]
      obtain ⟨s, hs⟩ := exists_slTwo_embedSpinHom_eq_givensRatGL hk t
      exact ⟨⟨embedSpinHom hk s, embedSpinHom_mem_specialOrthogonalPQ hk 1 hw s⟩,
        hkill_triple hk 1 hw s, hs⟩
    · rcases Set.mem_iUnion.1 hx with ⟨j₁, hx⟩; rcases Set.mem_iUnion.1 hx with ⟨j₂, hx⟩
      rcases Set.mem_iUnion.1 hx with ⟨hj, t, rfl⟩
      let i0 : Fin p := ⟨0, hp⟩
      let k : Fin 3 → Fin (p + q) := ![Fin.natAdd p j₁, Fin.natAdd p j₂, Fin.castAdd q i0]
      have hk : Function.Injective k := fin_triple_inj
        (fun h ↦ hj (Fin.natAdd_injective q p h)) (castAdd_ne_natAdd i0 j₁).symm
        (castAdd_ne_natAdd i0 j₂).symm
      have hw : ∀ m : Fin 3, signatureDiagWeights p q (k m) =
          (-1 : ℝ) * signatureDiagWeights 2 1 m := fun m ↦ by
        fin_cases m <;> simp [k, hw21.1, hw21.2.1, hw21.2.2]
      obtain ⟨s, hs⟩ := exists_slTwo_embedSpinHom_eq_givensRatGL hk t
      exact ⟨⟨embedSpinHom hk s, embedSpinHom_mem_specialOrthogonalPQ hk (-1) hw s⟩,
        hkill_triple hk (-1) hw s, hs⟩
    · rcases Set.mem_iUnion.1 hx with ⟨i, hx⟩; rcases Set.mem_iUnion.1 hx with ⟨j, t, rfl⟩
      have hpos_kill : ∀ u : ℝˣ, (0 : ℝ) < u →
          ρ ⟨boostCurveGL p q i j u, boostCurveGL_mem_specialOrthogonalPQ p q i j u⟩ = 1 := by
        intro u hu
        by_cases hp2 : 2 ≤ p
        · obtain ⟨i', hi'⟩ := exists_other_fin hp2 i
          let k : Fin 3 → Fin (p + q) := ![Fin.castAdd q i, Fin.castAdd q i', Fin.natAdd p j]
          have hk : Function.Injective k := fin_triple_inj
            (fun h ↦ hi' (Fin.castAdd_injective p q h)) (castAdd_ne_natAdd i j)
            (castAdd_ne_natAdd i' j)
          have hw : ∀ m : Fin 3, signatureDiagWeights p q (k m) =
              (1 : ℝ) * signatureDiagWeights 2 1 m := fun m ↦ by
            fin_cases m <;> simp [k, hw21.1, hw21.2.1, hw21.2.2]
          obtain ⟨s, hs⟩ := exists_slTwo_embedSpinHom_eq_boost_pos hk hu
          have hEq : embedSpinHom hk s = boostCurveGL p q i j u := Units.ext hs
          exact (Subtype.ext hEq : (⟨embedSpinHom hk s,
            embedSpinHom_mem_specialOrthogonalPQ hk 1 hw s⟩ : specialOrthogonalPQ p q) =
              ⟨boostCurveGL p q i j u, boostCurveGL_mem_specialOrthogonalPQ p q i j u⟩) ▸
            hkill_triple hk 1 hw s
        · obtain ⟨j', hj'⟩ := exists_other_fin (by omega : 2 ≤ q) j
          let k : Fin 3 → Fin (p + q) := ![Fin.natAdd p j, Fin.natAdd p j', Fin.castAdd q i]
          have hk : Function.Injective k := fin_triple_inj
            (fun h ↦ hj' (Fin.natAdd_injective q p h)) (castAdd_ne_natAdd i j).symm
            (castAdd_ne_natAdd i j').symm
          have hw : ∀ m : Fin 3, signatureDiagWeights p q (k m) =
              (-1 : ℝ) * signatureDiagWeights 2 1 m := fun m ↦ by
            fin_cases m <;> simp [k, hw21.1, hw21.2.1, hw21.2.2]
          obtain ⟨s, hs⟩ := exists_slTwo_embedSpinHom_eq_boost_pos hk hu
          have hEq : embedSpinHom hk s = boostCurveGL p q i j u := Units.ext <| by
            rw [hs]; exact embedMat_boost2Mat_swap (castAdd_ne_natAdd i j) u
          exact (Subtype.ext hEq : (⟨embedSpinHom hk s,
            embedSpinHom_mem_specialOrthogonalPQ hk (-1) hw s⟩ : specialOrthogonalPQ p q) =
              ⟨boostCurveGL p q i j u, boostCurveGL_mem_specialOrthogonalPQ p q i j u⟩) ▸
            hkill_triple hk (-1) hw s
      refine ⟨⟨boostCurveGL p q i j t, boostCurveGL_mem_specialOrthogonalPQ p q i j t⟩, ?_, rfl⟩
      change ρ ⟨boostCurveGL p q i j t, boostCurveGL_mem_specialOrthogonalPQ p q i j t⟩ = 1
      obtain ⟨fρ, hfρ_poly, hfρ_eq⟩ := hρ
      obtain ⟨P, hP⟩ := hfρ_poly.comp
        (isPolyMatrixMap_embedMat (fin_pair_inj (castAdd_ne_natAdd i j)))
      have heq_f : ∀ u : ℝˣ, ∀ a b : Fin r,
          (ρ ⟨boostCurveGL p q i j u, boostCurveGL_mem_specialOrthogonalPQ p q i j u⟩ :
            Matrix (Fin r) (Fin r) ℝ) a b = matrixEval (boost2Mat u) (P a b) := fun u a b ↦ by
        rw [hfρ_eq]; exact hP (boost2Mat u) a b
      apply Matrix.GeneralLinearGroup.ext; intro a b
      let B : Fin 2 → Fin 2 → Polynomial ℝ := fun x y ↦
        if x = y then Polynomial.C (1 / 2 : ℝ) * (Polynomial.X ^ 2 + 1)
        else Polynomial.C (1 / 2 : ℝ) * (Polynomial.X ^ 2 - 1)
      have hAB : ∀ s ∈ (Set.univ \ ({0} : Set ℝ)), Polynomial.X.eval s ≠ 0 ∧
          ∀ x y, boost2Mat s x y = (B x y).eval s / Polynomial.X.eval s := fun s hs ↦
        ⟨by simpa using hs.2, fun x y ↦ by
          fin_cases x <;> fin_cases y <;> simp [boost2Mat, B] <;> field_simp [hs.2]⟩
      obtain ⟨d, Q, hQ⟩ := exists_poly_clearing boost2Mat B Polynomial.X hAB
        (P a b - C ((1 : Matrix (Fin r) (Fin r) ℝ) a b))
      have hQ0 : Q = 0 := by
        by_contra hQne
        have hfin : (Set.range fun n : ℕ ↦ (n : ℝ) + 1).Finite :=
          Q.roots.toFinset.finite_toSet.subset fun _ ⟨n, hn⟩ ↦ hn ▸ by
            rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQne, Polynomial.IsRoot]
            have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
            let u : ℝˣ := Units.mk0 ((n : ℝ) + 1) hpos.ne'
            rw [← hQ _ ⟨Set.mem_univ _, hpos.ne'⟩, matrixEval_sub, matrixEval_C]
            have hval := congrArg (fun M : GL (Fin r) ℝ ↦ (M : Matrix (Fin r) (Fin r) ℝ) a b)
              (hpos_kill u (by simpa [u] using hpos))
            rw [heq_f u a b, Units.val_one] at hval; simp [u] at hval; simp [hval]
        exact Set.infinite_range_of_injective
          (fun m n hmn ↦ Nat.cast_injective (R := ℝ) (by linarith)) hfin
      have hmul : (t : ℝ) ^ d * matrixEval (boost2Mat t)
          (P a b - C ((1 : Matrix (Fin r) (Fin r) ℝ) a b)) = 0 := by
        simpa [hQ0] using hQ t ⟨Set.mem_univ _, t.ne_zero⟩
      rw [heq_f t a b]; exact sub_eq_zero.1 <| by
        simpa using (mul_eq_zero.1 hmul).resolve_left (pow_ne_zero d t.ne_zero)
  obtain ⟨y, hyker, hyEq⟩ := hker g.2; exact (Subtype.ext hyEq : y = g) ▸ hyker

/-- For `1 ≤ p`, `1 ≤ q`, `3 ≤ p + q`, and strictly positive weights `μ`, `ν`, the weighted
indefinite special orthogonal group `SO(Q_{μ,ν})(ℝ)` has no compact algebraic factors. -/
theorem hasNoCompactFactors_specialOrthogonalIndefinite {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hpq : 3 ≤ p + q) {μ : Fin p → ℝ} {ν : Fin q → ℝ} (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j) :
    HasNoCompactFactors (specialOrthogonalIndefinite μ ν) := by
  rw [← hasNoCompactFactors_conj (indefiniteScaleGL μ ν hμ hν),
    map_conj_specialOrthogonalIndefinite hμ hν]
  exact hasNoCompactFactors_specialOrthogonalPQ hp hq hpq

/-- Sharpness witness: compact `SO(2, 0)(ℝ)` fails `HasNoCompactFactors`, showing that
indefiniteness (`1 ≤ p` and `1 ≤ q`) is essential. -/
theorem not_hasNoCompactFactors_specialOrthogonalPQ_two_zero :
    ¬ HasNoCompactFactors (specialOrthogonalPQ 2 0) := by
  intro hncf; have heq : specialOrthogonalPQ 2 0 = soTwoSubgroup := by
    ext g; rw [mem_specialOrthogonalPQ_iff]
    have hdiag : Matrix.diagonal (signatureDiagWeights 2 0) = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have h0 : signatureDiagWeights 2 0 0 = 1 := signatureDiagWeights_castAdd 2 0 0
      have h1 : signatureDiagWeights 2 0 1 = 1 := signatureDiagWeights_castAdd 2 0 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1]
    rw [hdiag, Matrix.mul_one]; constructor
    · rintro ⟨horth, hdet⟩
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) horth
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) horth
      have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) horth
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        ↓reduceIte, Fin.isValue, Fin.reduceEq] at h00 h01 h11
      rw [Fin.sum_univ_two] at h00 h01 h11; rw [Matrix.det_fin_two] at hdet
      have hsq : (g 0 0 - g 1 1) ^ 2 + (g 0 1 + g 1 0) ^ 2 = 0 := by nlinarith [h00, h01, h11, hdet]
      have h1 : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = g 1 1 :=
        sub_eq_zero.1 (by nlinarith [sq_nonneg (g 0 0 - g 1 1), sq_nonneg (g 0 1 + g 1 0)])
      have h2 : (g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = -g 0 1 := by
        nlinarith [sq_nonneg (g 0 0 - g 1 1), sq_nonneg (g 0 1 + g 1 0)]
      exact ⟨h1, h2, by nlinarith [h00, h2]⟩
    · rintro ⟨h1, h2, h3⟩; rw [h1] at h3
      refine ⟨by ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, h1, h2] <;>
          nlinarith [h3], by rw [Matrix.det_fin_two, h1, h2]; nlinarith [h3]⟩
  exact not_hasNoCompactFactors_soTwoSubgroup (heq ▸ hncf)

end NoCompactFactors

end RealMatrix
