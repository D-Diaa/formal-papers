module

public import PaperLib.LinearAlgebra.TensorAlgebra.ShuffleGroup
public import PaperLib.Probability.RoughPath.Sewing
public import PaperLib.Topology.ConstrainedRoughPaths.ChenGroup

import PaperLib.Probability.RoughPath.RoughPaths.SewingLemmaChenSignature.GubinelliYoungSewing

/-!
# Iterated Young Signatures, Chen's Identity, and Ree's Shuffle Algebra

Develops iterated Young signatures, Chen's multiplicative identity, Ree's shuffle relations, and
the step-two rough path tensor bridge built on `RoughPath.youngIntegral`, `TruncatedTensor`,
`TruncatedTensor.HasShuffleRelations`, and `RoughPath.chenMul`.

## Main definitions

- `PaperLib.ProbabilityTheory.RoughPathSewing.youngIteratedWord`,
  `PaperLib.ProbabilityTheory.RoughPathSewing.youngIteratedSig`: recursive iterated Young integrals
  along `x : ℝ → ι → ℝ` and their depth-`N` truncated tensor signatures.
- `PaperLib.ProbabilityTheory.RoughPathSewing.outerProd`,
  `PaperLib.ProbabilityTheory.RoughPathSewing.transposeLin`,
  `PaperLib.ProbabilityTheory.RoughPathSewing.toTruncatedTensorTwo`: bilinear outer product,
  linear matrix transpose, and canonical embedding of step-two pairs into `TruncatedTensor R ι 2`.
- `PaperLib.ProbabilityTheory.RoughPathSewing.levyAreaPathWitness`: explicit `(1 / 2)`-Hölder
  weakly geometric 2-rough path on `ℝ²` with nontrivial Lévy area.

## Main results

- `PaperLib.ProbabilityTheory.RoughPathSewing.holderOnWith_youngIteratedWord`,
  `PaperLib.ProbabilityTheory.RoughPathSewing.youngIteratedSig_chenMul`,
  `PaperLib.ProbabilityTheory.RoughPathSewing.youngIteratedSig_hasShuffleRelations`: Hölder
  regularity of iterated Young coordinates, Chen's multiplicative identity, and Ree's shuffle
  relations for `α > 1 / 2` Hölder paths.
- `PaperLib.ProbabilityTheory.RoughPathSewing.toTruncatedTensorTwo_chenMul`,
  `PaperLib.ProbabilityTheory.RoughPathSewing.isGeometricStepTwo_iff_hasShuffleRelations`,
  `PaperLib.ProbabilityTheory.RoughPathSewing.chenIdentity_iteratedSignature_shuffleHom`: step-two
  Chen and shuffle homomorphism bridge.

## References

- K.-T. Chen, *Integration of paths, geometric invariants and a generalized Baker-Hausdorff
  formula*, Ann. of Math. **65** (1957), no. 1, 163–178, DOI `10.2307/1969671`.
- R. Ree, *Lie elements and an algebra associated with shuffles*, Ann. of Math. **68** (1958),
  no. 2, 210–220, DOI `10.2307/1970243`.
- P. K. Friz and N. B. Victoir, *Multidimensional Stochastic Processes as Rough Paths*, Cambridge
  Univ. Press, 2010, DOI `10.1017/cbo9780511845079`.
-/

public section

open scoped NNReal Topology

namespace PaperLib.ProbabilityTheory.RoughPathSewing

/-! ### 1. Iterated Young Signatures, Chen's Identity, and Ree's Shuffle Homomorphism -/

section IteratedSignatures

section YoungSignature

/-- Recursive iterated Young integral along `x : ℝ → ι → ℝ` on `(s, t)` indexed by
word length `j : ℕ` and `w : Fin j → ι`. -/
@[expose] noncomputable def youngIteratedWord {ι : Type*} (x : ℝ → ι → ℝ) (s t : ℝ) :
    (j : ℕ) → (Fin j → ι) → ℝ
  | 0, _ => 1
  | j + 1, w => RoughPath.youngIntegral
      (fun r ↦ (youngIteratedWord x s r j (Fin.init w)) • ContinuousLinearMap.id ℝ ℝ)
      (fun r ↦ x r (w (Fin.last j))) (s, t)

@[simp] theorem youngIteratedWord_zero {ι : Type*} (x : ℝ → ι → ℝ) (s t : ℝ) (w : Fin 0 → ι) :
    youngIteratedWord x s t 0 w = 1 := rfl

@[simp] theorem youngIteratedWord_succ {ι : Type*} (x : ℝ → ι → ℝ) (s t : ℝ) (j : ℕ)
    (w : Fin (j + 1) → ι) :
    youngIteratedWord x s t (j + 1) w = RoughPath.youngIntegral
      (fun r ↦ (youngIteratedWord x s r j (Fin.init w)) • ContinuousLinearMap.id ℝ ℝ)
      (fun r ↦ x r (w (Fin.last j))) (s, t) := rfl

/-- Depth-`N` iterated Young signature of `x : ℝ → ι → ℝ` over `(s, t)` in
`TruncatedTensor ℝ ι N`. -/
@[expose] noncomputable def youngIteratedSig {ι : Type*} (N : ℕ) (x : ℝ → ι → ℝ) (s t : ℝ) :
    TruncatedTensor ℝ ι N :=
  ⟨fun j w ↦ youngIteratedWord x s t j.val w⟩

theorem youngIteratedSig_def {ι : Type*} (N : ℕ) (x : ℝ → ι → ℝ) (s t : ℝ) :
    youngIteratedSig N x s t = ⟨fun j w ↦ youngIteratedWord x s t j.val w⟩ := rfl

@[simp] theorem coeff_youngIteratedSig {ι : Type*} (N : ℕ) (x : ℝ → ι → ℝ) (s t : ℝ)
    (j : Fin (N + 1)) (w : Fin j.val → ι) :
    (youngIteratedSig N x s t).coeff j w = youngIteratedWord x s t j.val w := rfl

@[simp] theorem levelZero_youngIteratedSig {ι : Type*} (N : ℕ) (x : ℝ → ι → ℝ) (s t : ℝ) :
    (youngIteratedSig N x s t).levelZero = 1 := rfl

private lemma youngIteratedWord_congr_len {ι : Type*} {x : ℝ → ι → ℝ} {s t : ℝ} {j₁ j₂ : ℕ}
    (hj : j₁ = j₂) {w₁ : Fin j₁ → ι} {w₂ : Fin j₂ → ι}
    (hw : ∀ k : Fin j₁, w₁ k = w₂ ⟨k.val, hj ▸ k.isLt⟩) :
    youngIteratedWord x s t j₁ w₁ = youngIteratedWord x s t j₂ w₂ := by
  subst hj; congr 1; ext k; exact hw k

private lemma holderOnWith_const_mul {C α : ℝ≥0} {f : ℝ → ℝ} {S : Set ℝ} (c : ℝ)
    (hf : HolderOnWith C α f S) :
    HolderOnWith (Real.toNNReal |c| * C) α (fun r ↦ c * f r) S := by
  refine holderOnWith_of_norm_sub_le fun s t hs ht ↦ ?_
  have h1 := norm_sub_le_of_holderOnWith hf hs ht
  rw [Real.norm_eq_abs] at h1 ⊢
  rw [show c * f t - c * f s = c * (f t - f s) by ring, abs_mul, NNReal.coe_mul,
    Real.coe_toNNReal _ (abs_nonneg _), mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

/-- Every iterated Young integral coordinate `r ↦ youngIteratedWord x s₀ r j w` is `α`-Hölder on
`[a, b]` when each coordinate of `x` is `α`-Hölder with `1 / 2 < α`. -/
theorem holderOnWith_youngIteratedWord {ι : Type*} {a b : ℝ} {α : ℝ≥0}
    (hα : (1 / 2 : ℝ) < α) {x : ℝ → ι → ℝ}
    (hx : ∀ i : ι, ∃ C : ℝ≥0, HolderOnWith C α (fun r ↦ x r i) (Set.Icc a b))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Icc a b) :
    ∀ (j : ℕ) (w : Fin j → ι),
      ∃ C : ℝ≥0, HolderOnWith C α (fun r ↦ youngIteratedWord x s₀ r j w) (Set.Icc a b) := by
  have hα_pos : 0 < α := by exact_mod_cast (by linarith : (0 : ℝ) < α)
  have h2α : 1 < (α : ℝ) + (α : ℝ) := by linarith
  intro j
  induction j with
  | zero => intro _; exact ⟨0, holderOnWith_of_norm_sub_le fun _ _ _ _ ↦ by simp⟩
  | succ j ih =>
    intro w
    obtain ⟨C₁, hC₁⟩ := ih (Fin.init w)
    obtain ⟨C₂, hC₂⟩ := hx (w (Fin.last j))
    exact holderOnWith_youngIntegral hα_pos hα_pos h2α hC₂ (holderOnWith_smul_id hC₁) hs₀

private lemma youngIteratedWord_chenMul {ι : Type*} {a b : ℝ} {α : ℝ≥0}
    (hα : (1 / 2 : ℝ) < α) {x : ℝ → ι → ℝ}
    (hx : ∀ i : ι, ∃ C : ℝ≥0, HolderOnWith C α (fun r ↦ x r i) (Set.Icc a b)) :
    ∀ (j : ℕ) ⦃s u t : ℝ⦄, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b →
      ∀ (w : Fin j → ι), youngIteratedWord x s t j w =
        ∑ c : Fin (j + 1),
          youngIteratedWord x s u c.val (Fin.take c.val (Nat.le_of_lt_succ c.isLt) w) *
            youngIteratedWord x u t (j - c.val)
              (Fin.subword c.val (j - c.val) (by omega) w) := by
  have hα_pos : 0 < α := by exact_mod_cast (by linarith : (0 : ℝ) < α)
  have h2α : 1 < (α : ℝ) + (α : ℝ) := by linarith
  intro j
  induction j with
  | zero => intro s u t _ _ _ w; simp
  | succ j ih =>
    intro s u t hs hu ht w
    obtain ⟨C_L, hC_L⟩ := holderOnWith_youngIteratedWord hα hx hs j (Fin.init w)
    obtain ⟨C_R, hC_R⟩ := hx (w (Fin.last j))
    have hsplit : youngIteratedWord x s t (j + 1) w = youngIteratedWord x s u (j + 1) w +
        RoughPath.youngIntegral
          (fun r ↦ (youngIteratedWord x s r j (Fin.init w)) • ContinuousLinearMap.id ℝ ℝ)
          (fun r ↦ x r (w (Fin.last j))) (u, t) := by
      simpa only [youngIteratedWord_succ] using
        RoughPath.isChaslesAdditiveOn_youngIntegral_of_holderOnWith hα_pos hα_pos h2α hC_R
          (holderOnWith_smul_id hC_L) hs hu ht
    let A : Fin (j + 1) → ℝ := fun c ↦
      youngIteratedWord x s u c.val (Fin.take c.val (Nat.le_of_lt_succ c.isLt) (Fin.init w))
    let F : Fin (j + 1) → ℝ → ℝ := fun c r ↦
      youngIteratedWord x u r (j - c.val) (Fin.subword c.val (j - c.val) (by omega) (Fin.init w))
    have hF : ∀ c : Fin (j + 1), ∃ C : ℝ≥0, HolderOnWith C α (F c) (Set.Icc a b) :=
      fun c ↦ holderOnWith_youngIteratedWord hα hx hu (j - c.val) _
    have hAF : ∀ c ∈ (Finset.univ : Finset (Fin (j + 1))), ∃ C : ℝ≥0,
        HolderOnWith C α (fun r ↦ (A c * F c r) • ContinuousLinearMap.id ℝ ℝ) (Set.Icc a b) :=
      fun c _ ↦ let ⟨C, hC⟩ := hF c; ⟨_, holderOnWith_smul_id (holderOnWith_const_mul (A c) hC)⟩
    have hcongr : RoughPath.youngIntegral
          (fun r ↦ (youngIteratedWord x s r j (Fin.init w)) • ContinuousLinearMap.id ℝ ℝ)
          (fun r ↦ x r (w (Fin.last j))) (u, t) =
        RoughPath.youngIntegral
          (fun r ↦ ∑ c : Fin (j + 1), (A c * F c r) • ContinuousLinearMap.id ℝ ℝ)
          (fun r ↦ x r (w (Fin.last j))) (u, t) := by
      refine youngIntegral_congr_Icc (fun r hr ↦ ?_) (fun _ _ ↦ rfl) hu ht
      rw [ih hs hu hr (Fin.init w), Finset.sum_smul]
    have hsum := youngIntegral_finset_sum_left h2α Finset.univ hC_R hAF hu ht
    have hterm : ∀ c : Fin (j + 1),
        RoughPath.youngIntegral (fun r ↦ (A c * F c r) • ContinuousLinearMap.id ℝ ℝ)
          (fun r ↦ x r (w (Fin.last j))) (u, t) =
        youngIteratedWord x s u c.val (Fin.take c.val (by omega) w) *
          youngIteratedWord x u t (j + 1 - c.val)
            (Fin.subword c.val (j + 1 - c.val) (by omega) w) := fun c ↦ by
      obtain ⟨C, hC⟩ := hF c
      have hsm := youngIntegral_smul_left h2α (A c) hC_R (holderOnWith_smul_id hC) hu ht
      have hcl : (fun r ↦ (A c * F c r) • ContinuousLinearMap.id ℝ ℝ) =
          fun r ↦ A c • ((F c r) • ContinuousLinearMap.id ℝ ℝ) := by ext r; rw [mul_smul]
      rw [hcl, hsm, smul_eq_mul]; congr 1
      have hj1 : j - c.val + 1 = j + 1 - c.val := by omega
      let w' : Fin (j - c.val + 1) → ι := fun k ↦ w ⟨c.val + k.val, by omega⟩
      have hsub := youngIteratedWord_congr_len (x := x) (s := u) (t := t) hj1
        (w₁ := w') (w₂ := Fin.subword c.val (j + 1 - c.val) (by omega) w) fun _ ↦ rfl
      rw [← hsub, youngIteratedWord_succ]
      have hlast : w' (Fin.last (j - c.val)) = w (Fin.last j) := by
        dsimp only [w', Fin.last]; congr 1; ext; dsimp; omega
      rw [hlast]; rfl
    rw [hsplit, hcongr, hsum, Finset.sum_congr rfl fun c _ ↦ hterm c]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    have hlast_term : youngIteratedWord x s u (Fin.last (j + 1)).val
          (Fin.take (Fin.last (j + 1)).val (by omega) w) *
        youngIteratedWord x u t (j + 1 - (Fin.last (j + 1)).val)
          (Fin.subword (Fin.last (j + 1)).val (j + 1 - (Fin.last (j + 1)).val) (by omega) w) =
        youngIteratedWord x s u (j + 1) w := by
      have hsub0 : j + 1 - (Fin.last (j + 1)).val = 0 := by simp
      have h1 : youngIteratedWord x s u (Fin.last (j + 1)).val
            (Fin.take (Fin.last (j + 1)).val (by omega) w) = youngIteratedWord x s u (j + 1) w :=
        youngIteratedWord_congr_len (by simp) fun _ ↦ rfl
      have h2 : youngIteratedWord x u t (j + 1 - (Fin.last (j + 1)).val)
            (Fin.subword (Fin.last (j + 1)).val (j + 1 - (Fin.last (j + 1)).val) (by omega) w) =
          1 :=
        (youngIteratedWord_congr_len hsub0 (w₂ := Fin.elim0) fun k ↦
          Fin.elim0 (Fin.cast hsub0 k)).trans (youngIteratedWord_zero _ _ _ Fin.elim0)
      rw [h1, h2, mul_one]
    rw [hlast_term, add_comm]; simp only [Fin.val_castSucc]

/-- Chen's multiplicative identity for `youngIteratedSig`:
`S_{s, u} * S_{u, t} = S_{s, t}` in `TruncatedTensor ℝ ι N` for all `s, u, t ∈ [a, b]`. -/
theorem youngIteratedSig_chenMul {ι : Type*} (N : ℕ) {a b : ℝ} {α : ℝ≥0}
    (hα : (1 / 2 : ℝ) < α) {x : ℝ → ι → ℝ}
    (hx : ∀ i : ι, ∃ C : ℝ≥0, HolderOnWith C α (fun r ↦ x r i) (Set.Icc a b))
    {s u t : ℝ} (hs : s ∈ Set.Icc a b) (hu : u ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    youngIteratedSig N x s u * youngIteratedSig N x u t = youngIteratedSig N x s t := by
  ext j w
  simp only [TruncatedTensor.coeff_mul, coeff_youngIteratedSig]
  exact (youngIteratedWord_chenMul hα hx j.val hs hu ht w).symm

private noncomputable def youngListWord {ι : Type*} (x : ℝ → ι → ℝ) (s t : ℝ) (w : List ι) : ℝ :=
  youngIteratedWord x s t w.length (fun r ↦ w[r.val])

private lemma youngListWord_nil {ι : Type*} (x : ℝ → ι → ℝ) (s t : ℝ) :
    youngListWord x s t [] = 1 := rfl

private lemma youngListWord_append_singleton {ι : Type*} (x : ℝ → ι → ℝ) (s t : ℝ)
    (w : List ι) (a : ι) :
    youngListWord x s t (w ++ [a]) = RoughPath.youngIntegral
      (fun r ↦ (youngListWord x s r w) • ContinuousLinearMap.id ℝ ℝ)
      (fun r ↦ x r a) (s, t) := by
  have h1 := youngIteratedWord_congr_len (x := x) (s := s) (t := t)
    (j₁ := (w ++ [a]).length) (j₂ := w.length + 1) (by simp)
    (w₁ := fun r ↦ (w ++ [a])[r.val])
    (w₂ := Fin.snoc (fun r : Fin w.length ↦ w[r.val]) a) fun r ↦ by
      by_cases hr : r.val < w.length
      · simp [List.getElem_append_left hr, Fin.snoc, hr]
      · have hre : r.val = w.length := by
          have hlt := r.isLt; simp only [List.length_append, List.length_singleton] at hlt; omega
        simp [Fin.snoc, hre]
  rw [youngListWord, h1, youngIteratedWord_succ]
  congr 2
  · ext r; simp [Fin.init_snoc]; rfl
  · simp [Fin.snoc]

private lemma youngListWord_diag_append {ι : Type*} {a b : ℝ} {α : ℝ≥0}
    (hα : (1 / 2 : ℝ) < α) {x : ℝ → ι → ℝ}
    (hx : ∀ i : ι, ∃ C : ℝ≥0, HolderOnWith C α (fun r ↦ x r i) (Set.Icc a b))
    {s : ℝ} (hs : s ∈ Set.Icc a b) (w : List ι) (c : ι) :
    youngListWord x s s (w ++ [c]) = 0 := by
  have hα_pos : 0 < α := by exact_mod_cast (by linarith : (0 : ℝ) < α)
  obtain ⟨Cw, hCw⟩ := holderOnWith_youngIteratedWord hα hx hs w.length (fun r ↦ w[r.val])
  obtain ⟨Cc, hCc⟩ := hx c
  have hch := RoughPath.isChaslesAdditiveOn_youngIntegral_of_holderOnWith
    hα_pos hα_pos (by linarith) hCc (holderOnWith_smul_id hCw) hs hs hs
  rw [youngListWord_append_singleton]; dsimp only [youngListWord]; linarith

private lemma holderOnWith_list_sum {ι' : Type*} {a b : ℝ} {β : ℝ≥0} (l : List ι')
    {Y : ι' → ℝ → ℝ} (hY : ∀ w ∈ l, ∃ C : ℝ≥0, HolderOnWith C β (Y w) (Set.Icc a b)) :
    ∃ C : ℝ≥0, HolderOnWith C β (fun r ↦ (l.map fun w ↦ Y w r).sum) (Set.Icc a b) := by
  induction l with
  | nil => exact ⟨0, holderOnWith_of_norm_sub_le fun _ _ _ _ ↦ by simp⟩
  | cons z zs ih =>
    obtain ⟨Cz, hCz⟩ := hY z (by simp)
    obtain ⟨Czs, hCzs⟩ := ih fun u hu ↦ hY u (by simp [hu])
    exact ⟨_, holderOnWith_add_fun hCz hCzs⟩

private lemma youngIntegral_list_sum_left {ι' : Type*} {a b : ℝ} {α β C_X : ℝ≥0}
    (hαβ : 1 < (α : ℝ) + (β : ℝ)) (l : List ι') {X : ℝ → ℝ} {Y : ι' → ℝ → ℝ}
    (hX : HolderOnWith C_X α X (Set.Icc a b))
    (hY : ∀ w ∈ l, ∃ C : ℝ≥0, HolderOnWith C β (Y w) (Set.Icc a b)) :
    ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b →
      RoughPath.youngIntegral
          (fun r ↦ (l.map fun w ↦ Y w r).sum • ContinuousLinearMap.id ℝ ℝ) X (s, t) =
        (l.map fun w ↦
          RoughPath.youngIntegral (fun r ↦ Y w r • ContinuousLinearMap.id ℝ ℝ) X (s, t)).sum := by
  induction l with
  | nil => intro s t _ _; simp only [List.map_nil, List.sum_nil, zero_smul, youngIntegral_zero_left]
  | cons w ws ih =>
    intro s t hs ht
    obtain ⟨Cw, hCw⟩ := hY w (by simp)
    have hws : ∀ z ∈ ws, ∃ C : ℝ≥0, HolderOnWith C β (Y z) (Set.Icc a b) :=
      fun z hz ↦ hY z (by simp [hz])
    obtain ⟨Cs, hCs⟩ := holderOnWith_list_sum ws hws
    have hadd := youngIntegral_add_left hαβ hX (holderOnWith_smul_id hCw)
      (holderOnWith_smul_id hCs) hs ht
    have heq : (fun r ↦ ((w :: ws).map fun z ↦ Y z r).sum • ContinuousLinearMap.id ℝ ℝ) =
        fun r ↦ Y w r • ContinuousLinearMap.id ℝ ℝ +
          (ws.map fun z ↦ Y z r).sum • ContinuousLinearMap.id ℝ ℝ := by ext r; simp [add_smul]
    rw [heq, hadd, List.map_cons, List.sum_cons, ih hws hs ht]

private lemma youngListWord_shuffle_aux {ι : Type*} {a b : ℝ} {α : ℝ≥0}
    (hα : (1 / 2 : ℝ) < α) {x : ℝ → ι → ℝ}
    (hx : ∀ i : ι, ∃ C : ℝ≥0, HolderOnWith C α (fun r ↦ x r i) (Set.Icc a b))
    {s : ℝ} (hs : s ∈ Set.Icc a b) :
    ∀ (n : ℕ) (u v : List ι), u.length + v.length = n → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc a b →
      youngListWord x s t u * youngListWord x s t v = List.shufSum (youngListWord x s t) u v := by
  have hα_pos : 0 < α := by exact_mod_cast (by linarith : (0 : ℝ) < α)
  have h2α : 1 < (α : ℝ) + (α : ℝ) := by linarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u v huv t ht
    rcases List.eq_nil_or_concat u with rfl | ⟨u', c, rfl⟩
    · simp [youngListWord_nil, List.shufSum_nil_left]
    · rw [List.concat_eq_append] at huv ⊢
      rcases List.eq_nil_or_concat v with rfl | ⟨v', d, rfl⟩
      · simp [youngListWord_nil, List.shufSum_nil_right]
      · rw [List.concat_eq_append] at huv ⊢
        obtain ⟨CF, hCF⟩ := holderOnWith_youngIteratedWord hα hx hs (u' ++ [c]).length
          (fun r ↦ (u' ++ [c])[r.val])
        obtain ⟨CG, hCG⟩ := holderOnWith_youngIteratedWord hα hx hs (v' ++ [d]).length
          (fun r ↦ (v' ++ [d])[r.val])
        have hibp : youngListWord x s t (u' ++ [c]) * youngListWord x s t (v' ++ [d]) =
            RoughPath.youngIntegral
                (fun r ↦ youngListWord x s r (u' ++ [c]) • ContinuousLinearMap.id ℝ ℝ)
                (fun r ↦ youngListWord x s r (v' ++ [d])) (s, t) +
              RoughPath.youngIntegral
                (fun r ↦ youngListWord x s r (v' ++ [d]) • ContinuousLinearMap.id ℝ ℝ)
                (fun r ↦ youngListWord x s r (u' ++ [c])) (s, t) := by
          have h := youngIntegral_mul_ibp hα_pos hα_pos h2α hCF hCG hs ht
          change youngListWord x s t (u' ++ [c]) * youngListWord x s t (v' ++ [d]) -
              youngListWord x s s (u' ++ [c]) * youngListWord x s s (v' ++ [d]) = _ at h
          rwa [youngListWord_diag_append hα hx hs u' c,
            youngListWord_diag_append hα hx hs v' d, mul_zero, sub_zero] at h
        have hcomp : ∀ (p q : List ι) (e : ι), p.length + q.length < n →
            RoughPath.youngIntegral
                (fun r ↦ (youngListWord x s r p) • ContinuousLinearMap.id ℝ ℝ)
                (fun r ↦ youngListWord x s r (q ++ [e])) (s, t) =
              List.shufSum (fun w ↦ youngListWord x s t (w ++ [e])) p q := fun p q e hpq ↦ by
          obtain ⟨Cp, hCp⟩ := holderOnWith_youngIteratedWord hα hx hs p.length (fun r ↦ p[r.val])
          obtain ⟨Cq, hCq⟩ := holderOnWith_youngIteratedWord hα hx hs q.length (fun r ↦ q[r.val])
          obtain ⟨Ce, hCe⟩ := hx e
          have hsub : RoughPath.youngIntegral
                (fun r ↦ youngListWord x s r p • ContinuousLinearMap.id ℝ ℝ)
                (fun r ↦ RoughPath.youngIntegral
                  (fun z ↦ youngListWord x s z q • ContinuousLinearMap.id ℝ ℝ)
                  (fun z ↦ x z e) (s, r)) (s, t) =
              RoughPath.youngIntegral
                (fun r ↦ (youngListWord x s r p * youngListWord x s r q) •
                  ContinuousLinearMap.id ℝ ℝ) (fun r ↦ x r e) (s, t) :=
            youngIntegral_comp_youngIntegral hα hCp hCq hCe hs hs ht
          rw [youngIntegral_congr_Icc (fun _ _ ↦ rfl)
              (fun r _ ↦ youngListWord_append_singleton x s r q e) hs ht, hsub,
            youngIntegral_congr_Icc (Y₂ := fun r ↦ ((List.shuffleWords p q).map fun w ↦
              youngListWord x s r w).sum • ContinuousLinearMap.id ℝ ℝ)
              (fun r hr ↦ by rw [ih _ hpq p q rfl hr, List.shufSum_def]) (fun _ _ ↦ rfl) hs ht,
            youngIntegral_list_sum_left h2α (List.shuffleWords p q) hCe
              (fun w _ ↦ holderOnWith_youngIteratedWord hα hx hs w.length (fun r ↦ w[r.val]))
              hs ht,
            List.shufSum_def]
          exact congrArg List.sum (List.map_congr_left fun w _ ↦
            (youngListWord_append_singleton x s t w e).symm)
        simp only [List.length_append, List.length_singleton] at huv
        have hlen1 : (u' ++ [c]).length + v'.length < n := by
          simp only [List.length_append, List.length_singleton]; omega
        have hlen2 : (v' ++ [d]).length + u'.length < n := by
          simp only [List.length_append, List.length_singleton]; omega
        rw [hibp, hcomp (u' ++ [c]) v' d hlen1, hcomp (v' ++ [d]) u' c hlen2,
          List.shufSum_comm (fun w ↦ youngListWord x s t (w ++ [c])) (v' ++ [d]) u',
          add_comm, List.shufSum_append_singleton]

/-- Ree's shuffle-product algebra homomorphism for `youngIteratedSig`: for every `α > 1 / 2`
Hölder path `x` on `[a, b]`, `(youngIteratedSig N x s t).HasShuffleRelations`. -/
theorem youngIteratedSig_hasShuffleRelations {ι : Type*} (N : ℕ) {a b : ℝ} {α : ℝ≥0}
    (hα : (1 / 2 : ℝ) < α) {x : ℝ → ι → ℝ}
    (hx : ∀ i : ι, ∃ C : ℝ≥0, HolderOnWith C α (fun r ↦ x r i) (Set.Icc a b))
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    (youngIteratedSig N x s t).HasShuffleRelations := by
  rw [TruncatedTensor.hasShuffleRelations_iff_evalWord]
  have heval : ∀ w : List ι, w.length ≤ N →
      (youngIteratedSig N x s t).evalWord w = youngListWord x s t w := fun w hw ↦ by
    rw [TruncatedTensor.evalWord_of_length_le _ hw, coeff_youngIteratedSig]; rfl
  refine ⟨by rw [heval [] (Nat.zero_le _), youngListWord_nil], fun u v huv ↦ ?_⟩
  rw [heval u (by omega), heval v (by omega),
    youngListWord_shuffle_aux hα hx hs (u.length + v.length) u v rfl ht,
    List.shufSum_def, List.shufSum_def]
  congr 1
  exact List.map_congr_left fun z hz ↦
    (heval z ((List.length_mem_shuffleWords hz).trans_le huv)).symm

end YoungSignature

section StepTwoBridge

/-- Bilinear outer product `(ι → R) →ₗ[R] (ι → R) →ₗ[R] Matrix ι ι R`. -/
@[expose] def outerProd (R ι : Type*) [CommSemiring R] :
    (ι → R) →ₗ[R] (ι → R) →ₗ[R] Matrix ι ι R where
  toFun u :=
    { toFun := fun v ↦ Matrix.of fun i j ↦ u i * v j
      map_add' := fun v₁ v₂ ↦ by ext i j; simp [mul_add]
      map_smul' := fun c v ↦ by ext i j; simp [mul_left_comm] }
  map_add' u₁ u₂ := by ext v i j; simp [add_mul]
  map_smul' c u := by ext v i j; simp [mul_assoc]

@[simp] theorem outerProd_apply {R ι : Type*} [CommSemiring R] (u v : ι → R) (i j : ι) :
    outerProd R ι u v i j = u i * v j := rfl

theorem outerProd_finTwo {R : Type*} [CommRing R] :
    outerProd R (Fin 2) = RoughPath.finTwoOuterProd R := by ext u v i j; rfl

/-- Linear transpose map on `Matrix ι ι R`. -/
@[expose] def transposeLin (R ι : Type*) [Semiring R] : Matrix ι ι R →ₗ[R] Matrix ι ι R where
  toFun := Matrix.transpose
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem transposeLin_apply {R ι : Type*} [Semiring R] (M : Matrix ι ι R) (i j : ι) :
    transposeLin R ι M i j = M j i := rfl

theorem transposeLin_finTwo {R : Type*} [CommRing R] :
    transposeLin R (Fin 2) = RoughPath.finTwoTranspose R := by ext M i j; rfl

/-- Canonical embedding of a step-two pair `((ι → R) × Matrix ι ι R)` into `TruncatedTensor R ι 2`
with level-0 scalar `1`. -/
@[expose] def toTruncatedTensorTwo {R ι : Type*} [One R]
    (p : (ι → R) × Matrix ι ι R) : TruncatedTensor R ι 2 :=
  ⟨fun j w ↦ if h0 : j.val = 0 then 1 else if h1 : j.val = 1 then p.1 (w ⟨0, by omega⟩)
    else p.2 (w ⟨0, by omega⟩) (w ⟨1, by omega⟩)⟩

theorem toTruncatedTensorTwo_def {R ι : Type*} [One R] (p : (ι → R) × Matrix ι ι R) :
    toTruncatedTensorTwo p = ⟨fun j w ↦ if h0 : j.val = 0 then 1
      else if h1 : j.val = 1 then p.1 (w ⟨0, by omega⟩)
      else p.2 (w ⟨0, by omega⟩) (w ⟨1, by omega⟩)⟩ := rfl

@[simp] theorem levelZero_toTruncatedTensorTwo {R ι : Type*} [One R]
    (p : (ι → R) × Matrix ι ι R) : (toTruncatedTensorTwo p).levelZero = 1 := rfl

@[simp] theorem coeff_toTruncatedTensorTwo_one {R ι : Type*} [One R]
    (p : (ι → R) × Matrix ι ι R) (w : Fin 1 → ι) :
    (toTruncatedTensorTwo p).coeff 1 w = p.1 (w 0) := rfl

@[simp] theorem coeff_toTruncatedTensorTwo_two {R ι : Type*} [One R]
    (p : (ι → R) × Matrix ι ι R) (w : Fin 2 → ι) :
    (toTruncatedTensorTwo p).coeff (2 : Fin 3) w = p.2 (w 0) (w 1) := rfl

theorem toTruncatedTensorTwo_injective {R ι : Type*} [One R] :
    Function.Injective (toTruncatedTensorTwo (R := R) (ι := ι)) := fun p q h ↦ by
  ext i
  · exact congrFun (congrArg (fun S : TruncatedTensor R ι 2 ↦ S.coeff (1 : Fin 3)) h) (fun _ ↦ i)
  · exact congrFun (congrArg (fun S : TruncatedTensor R ι 2 ↦ S.coeff (2 : Fin 3)) h) ![i, _]

/-- `toTruncatedTensorTwo` maps `RoughPath.chenMul (outerProd R ι)` to multiplication in
`TruncatedTensor R ι 2`. -/
theorem toTruncatedTensorTwo_chenMul {R ι : Type*} [CommRing R] (p q : (ι → R) × Matrix ι ι R) :
    toTruncatedTensorTwo (RoughPath.chenMul (outerProd R ι) p q) =
      toTruncatedTensorTwo p * toTruncatedTensorTwo q := by
  ext j w
  rcases j with ⟨j, hj⟩
  interval_cases j
  · simp [TruncatedTensor.coeff_mul, toTruncatedTensorTwo_def]
  · rw [TruncatedTensor.coeff_mul_level_one (by omega) (levelZero_toTruncatedTensorTwo p)
      (levelZero_toTruncatedTensorTwo q)]
    simp [RoughPath.chenMul_def, toTruncatedTensorTwo_def, add_comm]
  · rw [TruncatedTensor.coeff_mul_level_two le_rfl (levelZero_toTruncatedTensorTwo p)
      (levelZero_toTruncatedTensorTwo q)]
    simp [RoughPath.chenMul_def, toTruncatedTensorTwo_def, Fin.init]; ring

theorem toTruncatedTensorTwo_chenMul_finTwo {R : Type*} [CommRing R]
    (p q : (Fin 2 → R) × Matrix (Fin 2) (Fin 2) R) :
    toTruncatedTensorTwo (RoughPath.chenMul (RoughPath.finTwoOuterProd R) p q) =
      toTruncatedTensorTwo p * toTruncatedTensorTwo q := by
  rw [← outerProd_finTwo]; exact toTruncatedTensorTwo_chenMul p q

/-- Equivalence between `RoughPath.IsGeometricStepTwo` and
`(toTruncatedTensorTwo p).HasShuffleRelations`. -/
theorem isGeometricStepTwo_iff_hasShuffleRelations {R ι : Type*} [CommRing R]
    (p : (ι → R) × Matrix ι ι R) :
    RoughPath.IsGeometricStepTwo (outerProd R ι) (transposeLin R ι) p ↔
      (toTruncatedTensorTwo p).HasShuffleRelations := by
  rw [RoughPath.isGeometricStepTwo_iff, TruncatedTensor.hasShuffleRelations_iff_evalWord]
  have he0 : (toTruncatedTensorTwo p).evalWord [] = 1 :=
    (TruncatedTensor.evalWord_nil _).trans (levelZero_toTruncatedTensorTwo p)
  have he1 : ∀ i : ι, (toTruncatedTensorTwo p).evalWord [i] = p.1 i := fun i ↦ by
    rw [TruncatedTensor.evalWord_of_length_le _ (by simp)]; rfl
  have he2 : ∀ i j : ι, (toTruncatedTensorTwo p).evalWord [i, j] = p.2 i j := fun i j ↦ by
    rw [TruncatedTensor.evalWord_of_length_le _ (by simp)]; rfl
  constructor
  · intro hgeo
    refine ⟨he0, fun u v huv ↦ ?_⟩
    rcases u with _ | ⟨a, _ | ⟨a', u'⟩⟩
    · simp [he0, List.shufSum_nil_left]
    · rcases v with _ | ⟨b, _ | ⟨b', v'⟩⟩
      · simp [he0, List.shufSum_nil_right]
      · suffices p.1 a * p.1 b = p.2 a b + p.2 b a by
          simpa [List.shufSum_def, List.shuffleWords_cons_cons, List.shuffleWords_nil_left,
            List.shuffleWords_nil_right, he1, he2] using this
        exact (congrFun (congrFun hgeo a) b).symm
      · simp at huv; omega
    · rcases v with _ | ⟨b, v'⟩
      · simp [he0, List.shufSum_nil_right]
      · simp at huv; omega
  · rintro ⟨_, hshuf⟩
    ext i j
    have h := hshuf [i] [j] (by simp)
    simp [List.shufSum_def, List.shuffleWords_cons_cons, List.shuffleWords_nil_left,
      List.shuffleWords_nil_right, he1, he2] at h
    exact h.symm

theorem isGeometricStepTwo_finTwo_iff_hasShuffleRelations {R : Type*} [CommRing R]
    (p : (Fin 2 → R) × Matrix (Fin 2) (Fin 2) R) :
    RoughPath.IsGeometricStepTwo (RoughPath.finTwoOuterProd R) (RoughPath.finTwoTranspose R) p ↔
      (toTruncatedTensorTwo p).HasShuffleRelations := by
  rw [← outerProd_finTwo, ← transposeLin_finTwo]
  exact isGeometricStepTwo_iff_hasShuffleRelations p

theorem hasShuffleRelations_tuckerCongr_toTruncatedTensorTwo {R ι κ : Type*} [CommRing R]
    [Fintype ι] (A : Matrix κ ι R) {p : (ι → R) × Matrix ι ι R}
    (hp : RoughPath.IsGeometricStepTwo (outerProd R ι) (transposeLin R ι) p) :
    (TruncatedTensor.tuckerCongr A (toTruncatedTensorTwo p)).HasShuffleRelations :=
  ((isGeometricStepTwo_iff_hasShuffleRelations p).mp hp).tuckerCongr A

/-- **Chen's Identity and Ree's Shuffle-Product Algebra Homomorphism**:
(i) for any `α > 1 / 2` Hölder path `x : ℝ → ι → ℝ` on `[a, b]`, `youngIteratedSig N x` obeys
Chen's multiplicativity and Ree's shuffle relations in `TruncatedTensor ℝ ι N`;
(ii) for any weakly geometric step-two rough path `(X¹, X²)`, its tensor lift
`toTruncatedTensorTwo (X (s, t))` satisfies Chen's identity and Ree's shuffle relations in
`TruncatedTensor.shuffleSubmonoid ℝ ι 2`. -/
theorem chenIdentity_iteratedSignature_shuffleHom :
    (∀ {ι : Type*} (N : ℕ) {a b : ℝ} {α : ℝ≥0}, (1 / 2 : ℝ) < α →
      ∀ {x : ℝ → ι → ℝ},
        (∀ i : ι, ∃ C : ℝ≥0, HolderOnWith C α (fun r ↦ x r i) (Set.Icc a b)) →
      (∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b →
        youngIteratedSig N x s u * youngIteratedSig N x u t = youngIteratedSig N x s t) ∧
      (∀ ⦃s t : ℝ⦄, s ∈ Set.Icc a b → t ∈ Set.Icc a b →
        (youngIteratedSig N x s t).HasShuffleRelations ∧
          youngIteratedSig N x s t ∈ TruncatedTensor.shuffleSubmonoid ℝ ι N ∧
          (∀ u v : List ι, u.length + v.length ≤ N →
            (youngIteratedSig N x s t).evalWord u * (youngIteratedSig N x s t).evalWord v =
              List.shufSum (youngIteratedSig N x s t).evalWord u v))) ∧
    (∀ {ι : Type*} {X : ℝ × ℝ → (ι → ℝ) × Matrix ι ι ℝ},
      RoughPath.IsChenMultiplicative (outerProd ℝ ι) X →
      (∀ s t : ℝ, RoughPath.IsGeometricStepTwo (outerProd ℝ ι) (transposeLin ℝ ι) (X (s, t))) →
      (∀ s u t : ℝ, toTruncatedTensorTwo (X (s, t)) =
        toTruncatedTensorTwo (X (s, u)) * toTruncatedTensorTwo (X (u, t))) ∧
      (∀ s t : ℝ, (toTruncatedTensorTwo (X (s, t))).HasShuffleRelations ∧
        toTruncatedTensorTwo (X (s, t)) ∈ TruncatedTensor.shuffleSubmonoid ℝ ι 2)) := by
  refine ⟨fun {ι} N {a b} {α} hα {x} hx ↦ ⟨fun s u t hs hu ht ↦
      youngIteratedSig_chenMul N hα hx hs hu ht, fun s t hs ht ↦ ?_⟩,
    fun {ι} {X} hchen hgeo ↦ ⟨fun s u t ↦ ?_, fun s t ↦ ?_⟩⟩
  · have hsh := youngIteratedSig_hasShuffleRelations N hα hx hs ht
    exact ⟨hsh, TruncatedTensor.mem_shuffleSubmonoid_iff.mpr hsh,
      (TruncatedTensor.hasShuffleRelations_iff_evalWord.mp hsh).2⟩
  · rw [hchen s u t, toTruncatedTensorTwo_chenMul]
  · have hsh := (isGeometricStepTwo_iff_hasShuffleRelations (X (s, t))).mp (hgeo s t)
    exact ⟨hsh, TruncatedTensor.mem_shuffleSubmonoid_iff.mpr hsh⟩

end StepTwoBridge

end IteratedSignatures

/-! ### 2. Weakly Geometric 2-Rough Path with Nontrivial Lévy Area -/

section LevyAreaRoughPath

/-- Explicit `(1 / 2)`-Hölder weakly geometric 2-rough path on `ℝ²` combining a linear first-level
displacement along `![1, 0]` with a pure antisymmetric Lévy area twist. -/
@[expose] noncomputable def levyAreaPathWitness (st : ℝ × ℝ) :
    (Fin 2 → ℝ) × Matrix (Fin 2) (Fin 2) ℝ := RoughPath.chenMul (RoughPath.finTwoOuterProd ℝ)
  ((st.2 - st.1) • ![1, 0], ((st.2 - st.1) ^ 2 / 2) • RoughPath.finTwoOuterProd ℝ ![1, 0] ![1, 0])
  (0, (st.2 - st.1) • RoughPath.finTwoSkewMatrix ℝ)

theorem levyAreaPathWitness_def (st : ℝ × ℝ) :
    levyAreaPathWitness st = RoughPath.chenMul (RoughPath.finTwoOuterProd ℝ)
      ((st.2 - st.1) • ![1, 0], ((st.2 - st.1) ^ 2 / 2) •
        RoughPath.finTwoOuterProd ℝ ![1, 0] ![1, 0])
      (0, (st.2 - st.1) • RoughPath.finTwoSkewMatrix ℝ) := rfl

@[simp] theorem fst_levyAreaPathWitness (s t : ℝ) :
    (levyAreaPathWitness (s, t)).1 = (t - s) • ![1, 0] := by simp [levyAreaPathWitness]

@[simp] theorem snd_levyAreaPathWitness (s t : ℝ) :
    (levyAreaPathWitness (s, t)).2 = ((t - s) ^ 2 / 2) •
      RoughPath.finTwoOuterProd ℝ ![1, 0] ![1, 0] + (t - s) • RoughPath.finTwoSkewMatrix ℝ := by
  simp [levyAreaPathWitness]

theorem isChenMultiplicative_levyAreaPathWitness :
    RoughPath.IsChenMultiplicative (RoughPath.finTwoOuterProd ℝ) levyAreaPathWitness := by
  intro s u t; ext i j
  · fin_cases i <;> simp
  · fin_cases i <;> fin_cases j <;> simp [RoughPath.finTwoSkewMatrix_apply]; ring

theorem isGeometricStepTwo_levyAreaPathWitness (s t : ℝ) :
    RoughPath.IsGeometricStepTwo (RoughPath.finTwoOuterProd ℝ) (RoughPath.finTwoTranspose ℝ)
      (levyAreaPathWitness (s, t)) := by
  rw [RoughPath.isGeometricStepTwo_iff]; ext i j
  fin_cases i <;> fin_cases j <;> simp [RoughPath.finTwoSkewMatrix_apply]; ring

theorem hasShuffleRelations_toTruncatedTensorTwo_levyAreaPathWitness (s t : ℝ) :
    (toTruncatedTensorTwo (levyAreaPathWitness (s, t))).HasShuffleRelations :=
  (isGeometricStepTwo_finTwo_iff_hasShuffleRelations _).mp
    (isGeometricStepTwo_levyAreaPathWitness s t)

private lemma abs_le_rpow_half_of_le_one {x : ℝ} (hx : |x| ≤ 1) : |x| ≤ |x| ^ (1 / 2 : ℝ) := by
  rcases eq_or_lt_of_le (abs_nonneg x) with h0 | hpos
  · rw [← h0, Real.zero_rpow (by norm_num)]
  · have hr1 : |x| ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one (abs_nonneg _) hx (by norm_num)
    have hhalf : |x| = |x| ^ (1 / 2 : ℝ) * |x| ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hpos]; norm_num
    linarith [mul_le_mul_of_nonneg_left hr1 (Real.rpow_nonneg hpos.le (1 / 2 : ℝ))]

/-- Quantitative `(1 / 2)`-Hölder level-1 and `1`-Hölder level-2 bounds for `levyAreaPathWitness`
on `[0, 1]`. -/
theorem levyAreaPathWitness_holder_bounds :
    (∀ ⦃s t : ℝ⦄, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      ‖(levyAreaPathWitness (s, t)).1‖ ≤ 1 * |t - s| ^ (1 / 2 : ℝ)) ∧
    (∀ ⦃s t : ℝ⦄, s ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 → ∀ i j : Fin 2,
      |(levyAreaPathWitness (s, t)).2 i j| ≤ 1 * |t - s| ^ (1 : ℝ)) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1,
      HolderOnWith 1 (1 / 2 : ℝ≥0) (fun t ↦ (levyAreaPathWitness (s, t)).1) (Set.Icc 0 1)) ∧
    (∀ s ∈ Set.Icc (0 : ℝ) 1,
      HolderOnWith 1 1 (fun t i j ↦ (levyAreaPathWitness (s, t)).2 i j) (Set.Icc 0 1)) := by
  have he₀ : ‖(![1, 0] : Fin 2 → ℝ)‖ ≤ 1 := by
    rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i; fin_cases i <;> simp
  have hts1 : ∀ ⦃u v : ℝ⦄, u ∈ Set.Icc (0 : ℝ) 1 → v ∈ Set.Icc (0 : ℝ) 1 → |v - u| ≤ 1 :=
    fun u v hu hv ↦ abs_le.mpr ⟨by linarith [hu.2, hv.1], by linarith [hu.1, hv.2]⟩
  have h00 : ∀ a b : ℝ, (levyAreaPathWitness (a, b)).2 0 0 = (b - a) ^ 2 / 2 := fun a b ↦ by
    simp [RoughPath.finTwoSkewMatrix_apply]
  refine ⟨fun s t hs ht ↦ ?_, fun s t hs ht i j ↦ ?_, fun s _ ↦ ?_, fun s hs ↦ ?_⟩
  · rw [fst_levyAreaPathWitness, norm_smul, Real.norm_eq_abs, one_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) he₀).trans
      (abs_le_rpow_half_of_le_one (hts1 hs ht))
  · have h1 := hts1 hs ht
    rw [one_mul, Real.rpow_one]
    fin_cases i <;> fin_cases j
    · change |(levyAreaPathWitness (s, t)).2 0 0| ≤ |t - s|
      rw [h00, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
      have hsq : |t - s| ^ 2 ≤ |t - s| := by nlinarith [abs_nonneg (t - s)]
      linarith [abs_nonneg (t - s)]
    · simp [RoughPath.finTwoSkewMatrix_apply]
    · simp [RoughPath.finTwoSkewMatrix_apply, abs_sub_comm]
    · simp [RoughPath.finTwoSkewMatrix_apply]
  · refine holderOnWith_of_norm_sub_le fun u t hu ht ↦ ?_
    have heq : (levyAreaPathWitness (s, t)).1 - (levyAreaPathWitness (s, u)).1 =
        (t - u) • ![1, 0] := by simp only [fst_levyAreaPathWitness]; ext i; fin_cases i <;> simp
    rw [heq, norm_smul, Real.norm_eq_abs, NNReal.coe_one, one_mul]; push_cast
    exact (mul_le_of_le_one_right (abs_nonneg _) he₀).trans
      (abs_le_rpow_half_of_le_one (hts1 hu ht))
  · refine holderOnWith_of_norm_sub_le fun u t hu ht ↦ ?_
    simp only [NNReal.coe_one, one_mul, Real.rpow_one]
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]; intro i
    rw [pi_norm_le_iff_of_nonneg (abs_nonneg _)]; intro j
    fin_cases i <;> fin_cases j
    · change |(levyAreaPathWitness (s, t)).2 0 0 - (levyAreaPathWitness (s, u)).2 0 0| ≤ |t - u|
      rw [h00, h00,
        show (t - s) ^ 2 / 2 - (u - s) ^ 2 / 2 = ((t - s + (u - s)) / 2) * (t - u) by ring,
        abs_mul]
      have hmid : |(t - s + (u - s)) / 2| ≤ 1 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_one (by norm_num)]
        exact abs_le.mpr ⟨by linarith [hs.2, hu.1, ht.1], by linarith [hs.1, hu.2, ht.2]⟩
      exact mul_le_of_le_one_left (abs_nonneg _) hmid
    · simp [RoughPath.finTwoSkewMatrix_apply]
    · simp [RoughPath.finTwoSkewMatrix_apply, abs_sub_comm]
    · simp [RoughPath.finTwoSkewMatrix_apply]

end LevyAreaRoughPath

end PaperLib.ProbabilityTheory.RoughPathSewing
