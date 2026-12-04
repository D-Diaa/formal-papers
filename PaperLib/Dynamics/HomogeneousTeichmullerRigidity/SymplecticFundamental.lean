module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SymplecticWedge

/-!
# Fundamental Representations of `Sp(2g, ℝ)` and Symplectic Contraction

This module constructs the `k`-th fundamental representation `wedgeFund g k` (`1 ≤ k ≤ g`) of
`Sp(2g, ℝ)` inside `WedgeSpace g k`, proves exact top two singular values via Symplectic SVD,
and proves vanishing of the symplectic contraction on `wedgeFund g k`.
-/

@[expose] public section

open scoped Matrix InnerProductSpace BigOperators
open Matrix Module

namespace Dynamics
/-! ### 1. Fundamental representation `wedgeFund g k` and exact top two singular values -/

section FundamentalRep

/-- Signed permutation matrix sending basis vector `e_j` to `ε j • e_{σ j}`. -/
def signedPermMat (g : ℕ) (σ : Equiv.Perm (Fin (2 * g))) (ε : Fin (2 * g) → ℝ) :
    Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ :=
  Matrix.of fun i j ↦ if i = σ j then ε j else 0

lemma signedPermMat_def (g : ℕ) (σ : Equiv.Perm (Fin (2 * g))) (ε : Fin (2 * g) → ℝ) :
    signedPermMat g σ ε = Matrix.of fun i j ↦ if i = σ j then ε j else 0 := rfl

@[simp] lemma signedPermMat_apply (g : ℕ) (σ : Equiv.Perm (Fin (2 * g)))
    (ε : Fin (2 * g) → ℝ) (i j : Fin (2 * g)) :
    signedPermMat g σ ε i j = if i = σ j then ε j else 0 := rfl

lemma wedgeOp_signedPermMat_apply_basis (g k : ℕ) (σ : Equiv.Perm (Fin (2 * g)))
    (ε : Fin (2 * g) → ℝ) (J : WedgeIdx g k) :
    ∃ s : ℝ, |s| = 1 ∧
      wedgeOp g k (signedPermMat g σ ε) (wedgeBasis g k J) =
        (s * ∏ j ∈ J.1, ε j) •
          wedgeBasis g k ⟨J.1.image σ,
            by rw [Finset.card_image_of_injective _ σ.injective, J.2]⟩ := by
  let K : WedgeIdx g k :=
    ⟨J.1.image σ, by rw [Finset.card_image_of_injective _ σ.injective, J.2]⟩
  have hmem : ∀ r : Fin k, ∃ s : Fin k, wedgeEmb K s = σ (wedgeEmb J r) := fun r ↦ by
    have hr : σ (wedgeEmb J r) ∈ Set.range (wedgeEmb K) := by
      rw [range_wedgeEmb]
      exact Finset.mem_image_of_mem σ (wedgeEmb_mem J r)
    exact hr
  choose f hf using hmem
  have hf_inj : Function.Injective f := fun r₁ r₂ h ↦
    (wedgeEmb J).injective (σ.injective (by rw [← hf r₁, ← hf r₂, h]))
  let τ : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨((Equiv.Perm.sign τ : ℤ) : ℝ), by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h], ?_⟩
  rw [wedgeOp_apply_basis]
  rw [Finset.sum_eq_single K]
  · congr 1
    rw [wedgeMat_apply]
    have hsub : ((signedPermMat g σ ε).submatrix (wedgeEmb K) (wedgeEmb J)).submatrix τ id =
        Matrix.diagonal (fun r : Fin k ↦ ε (wedgeEmb J r)) := by
      ext r s
      simp only [Matrix.submatrix_apply, id_eq, signedPermMat, Matrix.of_apply,
        Matrix.diagonal_apply]
      have hτr : wedgeEmb K (τ r) = σ (wedgeEmb J r) := hf r
      simp only [hτr, σ.injective.eq_iff, (wedgeEmb J).injective.eq_iff]
      split_ifs with h
      · subst h; rfl
      · rfl
    have hdet := Matrix.det_permute τ ((signedPermMat g σ ε).submatrix (wedgeEmb K) (wedgeEmb J))
    rw [hsub, Matrix.det_diagonal] at hdet
    have hprod : ∏ r : Fin k, ε (wedgeEmb J r) = ∏ j ∈ J.1, ε j := by
      have himg : Finset.univ.image (wedgeEmb J) = J.1 := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        simpa using Set.ext_iff.mp (range_wedgeEmb J) x
      rw [← himg, Finset.prod_image (fun a _ b _ hab ↦ (wedgeEmb J).injective hab)]
    rw [hprod] at hdet
    have hsq : (((Equiv.Perm.sign τ : ℤ) : ℝ)) * (((Equiv.Perm.sign τ : ℤ) : ℝ)) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
    have hmul := congrArg ((((Equiv.Perm.sign τ : ℤ) : ℝ)) * ·) hdet
    rw [← mul_assoc, hsq, one_mul] at hmul
    exact hmul.symm
  · intro I _ hIK
    have hne : I.1 ≠ K.1 := fun h ↦ hIK (Subtype.ext h)
    have hex : ∃ i ∈ I.1, i ∉ K.1 := by
      by_contra hall
      push Not at hall
      exact hne (Finset.eq_of_subset_of_card_le hall (by rw [I.2, K.2]))
    obtain ⟨i, hiI, hiK⟩ := hex
    obtain ⟨r, hr⟩ : i ∈ Set.range (wedgeEmb I) := by rw [range_wedgeEmb]; exact hiI
    have h0 : wedgeMat g k (signedPermMat g σ ε) I J = 0 := by
      rw [wedgeMat_apply]
      refine Matrix.det_eq_zero_of_row_eq_zero r fun s ↦ ?_
      simp only [Matrix.submatrix_apply, signedPermMat, Matrix.of_apply, hr]
      split_ifs with h
      · exact (hiK (h ▸ Finset.mem_image_of_mem σ (wedgeEmb_mem J s))).elim
      · rfl
    rw [h0, zero_smul]
  · intro h; exact (h (Finset.mem_univ K)).elim

/-- Symplectic `90°` rotation on the `p`-th symplectic plane `(e_p, e_{rev p})`. -/
def sympRotMat (g : ℕ) (p : Fin g) : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ :=
  let ip : Fin (2 * g) := ⟨p.1, by omega⟩
  signedPermMat g (Equiv.swap ip ip.rev) (fun j ↦ if j = ip.rev then -1 else 1)

lemma sympRotMat_def (g : ℕ) (p : Fin g) :
    sympRotMat g p =
      signedPermMat g (Equiv.swap ⟨p.1, by omega⟩ (⟨p.1, by omega⟩ : Fin (2 * g)).rev)
        (fun j ↦ if j = (⟨p.1, by omega⟩ : Fin (2 * g)).rev then -1 else 1) := rfl

lemma isSympMat_sympRotMat (g : ℕ) (p : Fin g) : IsSympMat g (sympRotMat g p) := by
  let ip : Fin (2 * g) := ⟨p.1, by omega⟩
  have hip_ne : ip ≠ ip.rev := by
    intro h; have := congrArg Fin.val h; simp [ip, Fin.val_rev] at this; omega
  rw [isSympMat_iff_preserves_stdSympForm]
  intro u v
  have hmul : ∀ w : Fin (2 * g) → ℝ, ∀ i : Fin (2 * g),
      (sympRotMat g p *ᵥ w) i =
        if i = ip then -w ip.rev else if i = ip.rev then w ip else w i := fun w i ↦ by
    rw [Matrix.mulVec, dotProduct]
    change ∑ j,
      (if i = Equiv.swap ip ip.rev j then (if j = ip.rev then (-1 : ℝ) else 1) else 0) * w j = _
    rw [Finset.sum_eq_single (Equiv.swap ip ip.rev i)]
    · simp only [Equiv.swap_apply_self, ↓reduceIte]
      by_cases h1 : i = ip
      · subst h1; simp [Equiv.swap_apply_left]
      · by_cases h2 : i = ip.rev
        · subst h2; simp [h1, Equiv.swap_apply_right, hip_ne]
        · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
    · intro j _ hj
      have hne : i ≠ Equiv.swap ip ip.rev j := fun h ↦ hj (by rw [h, Equiv.swap_apply_self])
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [stdSympForm_apply, dotProduct, stdSympMat_mulVec_apply, hmul]
  refine (Fintype.sum_equiv (Equiv.swap ip ip.rev) _ _ fun i ↦ ?_).symm
  by_cases h1 : i = ip
  · subst h1
    have hs1 : stdSympSign g ip = 1 := by simp [stdSympSign_def, ip]
    have hs2 : stdSympSign g ip.rev = -1 := by rw [stdSympSign_rev, hs1]
    simp only [Equiv.swap_apply_left, hip_ne.symm, Fin.rev_rev, ↓reduceIte, hs1, hs2]
    ring
  · by_cases h2 : i = ip.rev
    · subst h2
      have hs1 : stdSympSign g ip = 1 := by simp [stdSympSign_def, ip]
      have hs2 : stdSympSign g ip.rev = -1 := by rw [stdSympSign_rev, hs1]
      simp only [Equiv.swap_apply_right, hip_ne.symm, Fin.rev_rev, ↓reduceIte, hs1, hs2]
      ring
    · have hr1 : i.rev ≠ ip := fun h ↦ h2 (by rw [← h, Fin.rev_rev])
      have hr2 : i.rev ≠ ip.rev := fun h ↦ h1 (by rw [← Fin.rev_rev i, h, Fin.rev_rev])
      simp [Equiv.swap_apply_of_ne_of_ne h1 h2, h1, h2, hr1, hr2]

/-- Permutation of `Fin (2 * g)` acting identically on the first `g` and reversed last `g`
coordinates via `π : Equiv.Perm (Fin g)`. -/
def sympPerm (g : ℕ) (π : Equiv.Perm (Fin g)) : Equiv.Perm (Fin (2 * g)) where
  toFun i := if h : i.1 < g then ⟨(π ⟨i.1, h⟩).1, by omega⟩
    else (⟨(π ⟨i.rev.1, by simp [Fin.val_rev]; omega⟩).1, by omega⟩ : Fin (2 * g)).rev
  invFun i := if h : i.1 < g then ⟨(π.symm ⟨i.1, h⟩).1, by omega⟩
    else (⟨(π.symm ⟨i.rev.1, by simp [Fin.val_rev]; omega⟩).1, by omega⟩ : Fin (2 * g)).rev
  left_inv i := by
    by_cases h : i.1 < g
    · simp [h]
    · have hr : ¬ ((⟨(π ⟨i.rev.1, by simp [Fin.val_rev]; omega⟩).1,
          by omega⟩ : Fin (2 * g)).rev).1 < g := by simp [Fin.val_rev]; omega
      simp only [h, hr, ↓reduceDIte, Fin.rev_rev]
      apply Fin.ext
      simp only [Fin.val_rev]
      change 2 * g - ((π.symm (π ⟨i.rev.1, by simp [Fin.val_rev]; omega⟩)).1 + 1) = i.1
      rw [π.symm_apply_apply]
      simp [Fin.val_rev]; omega
  right_inv i := by
    by_cases h : i.1 < g
    · simp [h]
    · have hr : ¬ ((⟨(π.symm ⟨i.rev.1, by simp [Fin.val_rev]; omega⟩).1,
          by omega⟩ : Fin (2 * g)).rev).1 < g := by simp [Fin.val_rev]; omega
      simp only [h, hr, ↓reduceDIte, Fin.rev_rev]
      apply Fin.ext
      simp only [Fin.val_rev]
      change 2 * g - ((π (π.symm ⟨i.rev.1, by simp [Fin.val_rev]; omega⟩)).1 + 1) = i.1
      rw [π.apply_symm_apply]
      simp [Fin.val_rev]; omega

lemma sympPerm_apply_lt (g : ℕ) (π : Equiv.Perm (Fin g)) {i : Fin (2 * g)} (hi : i.1 < g) :
    sympPerm g π i = ⟨(π ⟨i.1, hi⟩).1, by omega⟩ := by
  simp [sympPerm, hi]

/-- Symplectic coordinate permutation matrix induced by a permutation `π` of `Fin g`. -/
def sympPermMat (g : ℕ) (π : Equiv.Perm (Fin g)) : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ :=
  signedPermMat g (sympPerm g π) (fun _ ↦ 1)

lemma sympPermMat_def (g : ℕ) (π : Equiv.Perm (Fin g)) :
    sympPermMat g π = signedPermMat g (sympPerm g π) (fun _ ↦ 1) := rfl

lemma isSympMat_sympPermMat (g : ℕ) (π : Equiv.Perm (Fin g)) :
    IsSympMat g (sympPermMat g π) := by
  let σ := sympPerm g π
  have hσ_rev : ∀ i : Fin (2 * g), σ i.rev = (σ i).rev := fun i ↦ by
    dsimp only [σ, sympPerm]
    by_cases h : i.1 < g
    · have hr : ¬ i.rev.1 < g := by simp [Fin.val_rev]; omega
      simp only [Equiv.coe_fn_mk, h, hr, ↓reduceDIte, Fin.rev_rev]
    · have hr : i.rev.1 < g := by simp [Fin.val_rev]; omega
      simp only [Equiv.coe_fn_mk, h, hr, ↓reduceDIte, Fin.rev_rev]
  have hσ_sign : ∀ i : Fin (2 * g), stdSympSign g (σ i) = stdSympSign g i := fun i ↦ by
    rw [stdSympSign_def, stdSympSign_def]
    dsimp only [σ, sympPerm]
    by_cases h : i.1 < g
    · have hlt : (π ⟨i.1, h⟩).1 < g := (π ⟨i.1, h⟩).2
      simp only [Equiv.coe_fn_mk, h, ↓reduceDIte, ↓reduceIte, hlt]
    · have hge : ¬ (2 * g - ((π ⟨2 * g - (i.1 + 1), by omega⟩).1 + 1) < g) := by
        have := (π ⟨2 * g - (i.1 + 1), by omega⟩).2; omega
      simp only [Equiv.coe_fn_mk, h, ↓reduceDIte, ↓reduceIte, Fin.val_rev, hge]
  rw [isSympMat_iff_preserves_stdSympForm]
  intro u v
  have hmul : ∀ w : Fin (2 * g) → ℝ, ∀ i,
      (sympPermMat g π *ᵥ w) i = w (σ.symm i) := fun w i ↦ by
    rw [Matrix.mulVec, dotProduct]
    change ∑ j, (if i = σ j then (1 : ℝ) else 0) * w j = w (σ.symm i)
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp
    · intro j _ hj; simp [show i ≠ σ j from fun h ↦ hj (by rw [h, σ.symm_apply_apply])]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp only [stdSympForm_apply, dotProduct, stdSympMat_mulVec_apply, hmul]
  refine (Fintype.sum_equiv σ _ _ fun i ↦ ?_).symm
  rw [hσ_sign i, ← hσ_rev i, σ.symm_apply_apply, σ.symm_apply_apply]

/-- Top isotropic `k`-blade index `{0, 1, …, k - 1}` for `k ≤ g`. -/
def topWedgeIdx (g k : ℕ) (hk : k ≤ g) : WedgeIdx g k :=
  ⟨Finset.univ.filter fun i : Fin (2 * g) ↦ i.1 < k, by
    have heq : (Finset.univ.filter fun i : Fin (2 * g) ↦ i.1 < k) =
        Finset.univ.image (fun r : Fin k ↦ (⟨r.1, by omega⟩ : Fin (2 * g))) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, rfl⟩, fun ⟨r, hr⟩ ↦ by rw [← hr]; exact r.2⟩
    rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (Fin.mk.inj h)),
      Finset.card_univ, Fintype.card_fin]⟩

lemma mem_topWedgeIdx_iff {g k : ℕ} (hk : k ≤ g) (i : Fin (2 * g)) :
    i ∈ (topWedgeIdx g k hk).1 ↔ i.1 < k := by
  simp [topWedgeIdx]

/-- Second isotropic `k`-blade index `{0, …, k - 2, k}` for `1 ≤ k ≤ g`. -/
def secondWedgeIdx (g k : ℕ) (hk1 : 1 ≤ k) (hkg : k ≤ g) : WedgeIdx g k :=
  ⟨((topWedgeIdx g k hkg).1.erase ⟨k - 1, by omega⟩) ∪ {⟨k, by omega⟩}, by
    have hmem : (⟨k - 1, by omega⟩ : Fin (2 * g)) ∈ (topWedgeIdx g k hkg).1 := by
      simp only [mem_topWedgeIdx_iff]; omega
    have hnot : (⟨k, by omega⟩ : Fin (2 * g)) ∉
        (topWedgeIdx g k hkg).1.erase ⟨k - 1, by omega⟩ := by
      simp [mem_topWedgeIdx_iff]
    rw [Finset.union_comm, Finset.singleton_union, Finset.card_insert_of_notMem hnot,
      Finset.card_erase_of_mem hmem, (topWedgeIdx g k hkg).2]
    omega⟩

lemma secondWedgeIdx_ne_topWedgeIdx {g k : ℕ} (hk1 : 1 ≤ k) (hkg : k ≤ g) :
    secondWedgeIdx g k hk1 hkg ≠ topWedgeIdx g k hkg := by
  intro h
  have hmem : (⟨k, by omega⟩ : Fin (2 * g)) ∈ (secondWedgeIdx g k hk1 hkg).1 := by
    simp [secondWedgeIdx]
  rw [h, mem_topWedgeIdx_iff] at hmem
  exact lt_irrefl k hmem

/-- The `k`-th **fundamental representation** `W_k ⊆ ⋀^k (ℝ^{2g})` of `Sp(2g, ℝ)`, generated
as the `Sp(2g, ℝ)`-cyclic submodule of `e_{0,…,k-1}`. -/
noncomputable def wedgeFund (g k : ℕ) (hk : k ≤ g) : Submodule ℝ (WedgeSpace g k) :=
  Submodule.span ℝ
    {w | ∃ A, IsSympMat g A ∧ w = wedgeOp g k A (wedgeBasis g k (topWedgeIdx g k hk))}

lemma wedgeFund_def (g k : ℕ) (hk : k ≤ g) :
    wedgeFund g k hk = Submodule.span ℝ
      {w | ∃ A, IsSympMat g A ∧ w = wedgeOp g k A (wedgeBasis g k (topWedgeIdx g k hk))} := rfl

lemma topWedgeBasis_mem_wedgeFund {g k : ℕ} (hk : k ≤ g) :
    wedgeBasis g k (topWedgeIdx g k hk) ∈ wedgeFund g k hk := by
  refine Submodule.subset_span ⟨1, isSympMat_one g, ?_⟩
  rw [wedgeOp_one, LinearMap.id_apply]

lemma wedgeOp_mem_wedgeFund {g k : ℕ} (hk : k ≤ g)
    {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ} (hA : IsSympMat g A)
    {w : WedgeSpace g k} (hw : w ∈ wedgeFund g k hk) :
    wedgeOp g k A w ∈ wedgeFund g k hk := by
  refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun c _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hw
  rcases hx with ⟨B, hB, rfl⟩
  rw [← LinearMap.comp_apply, ← wedgeOp_mul]
  exact Submodule.subset_span ⟨A * B, isSympMat_mul hA hB, rfl⟩

lemma secondWedgeBasis_mem_wedgeFund {g k : ℕ} (hk1 : 1 ≤ k) (hkg : k ≤ g) :
    wedgeBasis g k (secondWedgeIdx g k hk1 hkg) ∈ wedgeFund g k hkg := by
  by_cases hlt : k < g
  · let p : Fin g := ⟨k - 1, by omega⟩
    let q : Fin g := ⟨k, hlt⟩
    let π := Equiv.swap p q
    have hmem := wedgeOp_mem_wedgeFund hkg (isSympMat_sympPermMat g π)
      (topWedgeBasis_mem_wedgeFund hkg)
    rw [sympPermMat_def] at hmem
    obtain ⟨s, hs, hval⟩ :=
      wedgeOp_signedPermMat_apply_basis g k (sympPerm g π) (fun _ ↦ 1) (topWedgeIdx g k hkg)
    rw [hval, Finset.prod_const_one, mul_one] at hmem
    have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hs; norm_num at hs
    have hidx : (⟨(topWedgeIdx g k hkg).1.image (sympPerm g π),
        by rw [Finset.card_image_of_injective _ (sympPerm g π).injective,
          (topWedgeIdx g k hkg).2]⟩ : WedgeIdx g k) = secondWedgeIdx g k hk1 hkg := by
      apply Subtype.ext
      ext i
      simp only [Finset.mem_image, mem_topWedgeIdx_iff, secondWedgeIdx, Finset.mem_union,
        Finset.mem_erase, Finset.mem_singleton]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hjg : j.1 < g := lt_of_lt_of_le hj hkg
        rw [sympPerm_apply_lt g π hjg]
        by_cases hj1 : j.1 = k - 1
        · right; ext; simp [π, p, q, show (⟨j.1, hjg⟩ : Fin g) = p from Fin.ext hj1]
        · left
          have hne_p : (⟨j.1, hjg⟩ : Fin g) ≠ p := fun h ↦ hj1 (Fin.mk.inj h)
          have hne_q : (⟨j.1, hjg⟩ : Fin g) ≠ q := fun h ↦ by
            have := Fin.mk.inj h; omega
          have hfix : π ⟨j.1, hjg⟩ = ⟨j.1, hjg⟩ := Equiv.swap_apply_of_ne_of_ne hne_p hne_q
          refine ⟨fun h ↦ hj1 (by simpa [hfix] using Fin.mk.inj h), ?_⟩
          simpa [hfix] using hj
      · rintro (⟨hne, hi⟩ | rfl)
        · refine ⟨i, hi, ?_⟩
          have hig : i.1 < g := lt_of_lt_of_le hi hkg
          have hne_p : (⟨i.1, hig⟩ : Fin g) ≠ p := fun h ↦ hne (Fin.ext (Fin.mk.inj h))
          have hne_q : (⟨i.1, hig⟩ : Fin g) ≠ q := fun h ↦ by
            have := Fin.mk.inj h; omega
          have hfix : π ⟨i.1, hig⟩ = ⟨i.1, hig⟩ := Equiv.swap_apply_of_ne_of_ne hne_p hne_q
          rw [sympPerm_apply_lt g π hig]
          exact Fin.ext (congrArg (fun x : Fin g ↦ x.1) hfix)
        · refine ⟨⟨k - 1, by omega⟩, by dsimp; omega, ?_⟩
          have hkg' : k - 1 < g := by omega
          rw [sympPerm_apply_lt g π hkg']
          ext; simp [π, p, q]
    rw [hidx] at hmem
    simpa [smul_smul, inv_mul_cancel₀ hs0] using Submodule.smul_mem _ s⁻¹ hmem
  · have hkg_eq : k = g := by omega
    subst k
    let p : Fin g := ⟨g - 1, by omega⟩
    have hmem := wedgeOp_mem_wedgeFund (le_refl g) (isSympMat_sympRotMat g p)
      (topWedgeBasis_mem_wedgeFund (le_refl g))
    rw [sympRotMat_def] at hmem
    obtain ⟨s, hs, hval⟩ :=
      wedgeOp_signedPermMat_apply_basis g g _ _ (topWedgeIdx g g (le_refl g))
    rw [hval] at hmem
    have hprod : ∏ j ∈ (topWedgeIdx g g (le_refl g)).1,
        (if j = (⟨p.1, by omega⟩ : Fin (2 * g)).rev then (-1 : ℝ) else 1) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      rw [mem_topWedgeIdx_iff] at hj
      have hne : j ≠ (⟨p.1, by omega⟩ : Fin (2 * g)).rev := fun h ↦ by
        have := congrArg Fin.val h; simp [p, Fin.val_rev] at this; omega
      simp [hne]
    rw [hprod, mul_one] at hmem
    have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hs; norm_num at hs
    have hrev_p : (⟨p.1, by omega⟩ : Fin (2 * g)).rev = ⟨g, by omega⟩ := by
      ext; simp [p, Fin.val_rev]; omega
    let σrot : Equiv.Perm (Fin (2 * g)) :=
      Equiv.swap (⟨p.1, by omega⟩ : Fin (2 * g)) (⟨p.1, by omega⟩ : Fin (2 * g)).rev
    have hidx : (⟨(topWedgeIdx g g (le_refl g)).1.image σrot, by
        rw [Finset.card_image_of_injective _ σrot.injective]
        exact (topWedgeIdx g g (le_refl g)).2⟩ : WedgeIdx g g) =
        secondWedgeIdx g g hk1 (le_refl g) := by
      apply Subtype.ext
      ext i
      simp only [σrot, Finset.mem_image, mem_topWedgeIdx_iff, secondWedgeIdx, Finset.mem_union,
        Finset.mem_erase, Finset.mem_singleton, hrev_p]
      constructor
      · rintro ⟨j, hj, rfl⟩
        by_cases hj1 : j = ⟨g - 1, by omega⟩
        · rw [hj1]; right; simp [p]
        · left
          have hj2 : j ≠ ⟨g, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          have hfix : Equiv.swap (⟨g - 1, by omega⟩ : Fin (2 * g)) ⟨g, by omega⟩ j = j :=
            Equiv.swap_apply_of_ne_of_ne hj1 hj2
          simpa [p, hfix] using ⟨hj1, hj⟩
      · rintro (⟨hne, hi⟩ | rfl)
        · refine ⟨i, hi, ?_⟩
          have hi2 : i ≠ ⟨g, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          simpa [p] using Equiv.swap_apply_of_ne_of_ne hne hi2
        · exact ⟨⟨g - 1, by omega⟩, by dsimp; omega, by simp [p]⟩
    rw [hidx] at hmem
    simpa [smul_smul, inv_mul_cancel₀ hs0] using Submodule.smul_mem _ s⁻¹ hmem

/-- Restriction of `wedgeOp g k A` to the fundamental representation `wedgeFund g k hk`. -/
noncomputable def wedgeFundOp {g k : ℕ} (hk : k ≤ g)
    (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) (hA : IsSympMat g A) :
    wedgeFund g k hk →ₗ[ℝ] wedgeFund g k hk :=
  (wedgeOp g k A).restrict fun _ hw ↦ wedgeOp_mem_wedgeFund hk hA hw

lemma wedgeFundOp_def {g k : ℕ} (hk : k ≤ g)
    (A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ) (hA : IsSympMat g A) :
    wedgeFundOp hk A hA =
      (wedgeOp g k A).restrict fun _ hw ↦ wedgeOp_mem_wedgeFund hk hA hw := rfl

lemma wedgeFundOp_one {g k : ℕ} (hk : k ≤ g) :
    wedgeFundOp hk 1 (isSympMat_one g) = LinearMap.id := by
  ext x; simp [wedgeFundOp_def, wedgeOp_one]

lemma wedgeFundOp_mul {g k : ℕ} (hk : k ≤ g)
    {A B : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ} (hA : IsSympMat g A) (hB : IsSympMat g B) :
    wedgeFundOp hk (A * B) (isSympMat_mul hA hB) =
      wedgeFundOp hk A hA ∘ₗ wedgeFundOp hk B hB := by
  ext x; simp [wedgeFundOp_def, wedgeOp_mul]

lemma wedgeFundOp_adjoint {g k : ℕ} (hk : k ≤ g)
    {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ} (hA : IsSympMat g A) :
    LinearMap.adjoint (wedgeFundOp hk A hA) = wedgeFundOp hk Aᵀ (isSympMat_transpose hA) := by
  refine ((LinearMap.eq_adjoint_iff (wedgeFundOp hk Aᵀ (isSympMat_transpose hA))
    (wedgeFundOp hk A hA)).mpr fun x y ↦ ?_).symm
  change ⟪wedgeOp g k Aᵀ x.1, y.1⟫_ℝ = ⟪x.1, wedgeOp g k A y.1⟫_ℝ
  rw [← wedgeOp_adjoint, LinearMap.adjoint_inner_left]

/-- Orthogonal symplectic matrices act by linear isometric equivalences on `wedgeFund g k`. -/
noncomputable def wedgeFundOrthoEquiv {g k : ℕ} (hk : k ≤ g)
    {U : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ} (hU_symp : IsSympMat g U)
    (hU_orth : Uᵀ * U = 1) : wedgeFund g k hk ≃ₗᵢ[ℝ] wedgeFund g k hk where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (wedgeFundOp hk U hU_symp) (wedgeFundOp hk Uᵀ (isSympMat_transpose hU_symp))
    (by
      rw [← wedgeFundOp_mul hk hU_symp (isSympMat_transpose hU_symp)]
      simp [mul_eq_one_comm.mp hU_orth, wedgeFundOp_one])
    (by
      rw [← wedgeFundOp_mul hk (isSympMat_transpose hU_symp) hU_symp]
      simp [hU_orth, wedgeFundOp_one])
  norm_map' x := wedgeOp_norm_of_ortho hU_orth x.1

/-- Product ordering lemma: for any positive antitone `d : Fin (2 * g) → ℝ` and `1 ≤ k ≤ g`,
`topWedgeIdx` maximizes `∏ i ∈ I.1, d i`, and every `I ≠ topWedgeIdx` is bounded above by
`secondWedgeIdx`. -/
private lemma prod_wedgeIdx_le_top_and_second {g k : ℕ} (hk1 : 1 ≤ k) (hkg : k ≤ g)
    {d : Fin (2 * g) → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_anti : Antitone d) (I : WedgeIdx g k) :
    (∏ i ∈ I.1, d i ≤ ∏ i ∈ (topWedgeIdx g k hkg).1, d i) ∧
    (I ≠ topWedgeIdx g k hkg →
      ∏ i ∈ I.1, d i ≤ ∏ i ∈ (secondWedgeIdx g k hk1 hkg).1, d i) := by
  have hrew : ∀ J : WedgeIdx g k,
      ∏ i ∈ J.1, d i = ∏ r : Fin k, d (wedgeEmb J r) := fun J ↦ by
    have himg : Finset.univ.image (wedgeEmb J) = J.1 := by
      ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      simpa using Set.ext_iff.mp (range_wedgeEmb J) x
    rw [← himg, Finset.prod_image (fun a _ b _ hab ↦ (wedgeEmb J).injective hab)]
  have hle_val : ∀ (J : WedgeIdx g k) (r : Fin k), r.1 ≤ (wedgeEmb J r).1 := by
    intro J r
    have haux : ∀ n (hn : n < k), n ≤ (wedgeEmb J ⟨n, hn⟩).1 := fun n ↦ by
      induction n with
      | zero => intro _; exact Nat.zero_le _
      | succ n ih =>
        intro hn
        have hlt : wedgeEmb J ⟨n, by omega⟩ < wedgeEmb J ⟨n + 1, hn⟩ :=
          (wedgeEmb J).strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self n))
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) hlt)
    exact haux r.1 r.2
  have htop_emb : ∀ r : Fin k, (wedgeEmb (topWedgeIdx g k hkg) r).1 = r.1 := by
    have hlt : ∀ r : Fin k, (wedgeEmb (topWedgeIdx g k hkg) r).1 < k := fun r ↦
      (mem_topWedgeIdx_iff hkg _).mp (wedgeEmb_mem _ r)
    intro r
    have hge := hle_val (topWedgeIdx g k hkg) r
    have hle : (wedgeEmb (topWedgeIdx g k hkg) r).1 ≤ r.1 := by
      by_contra hgt
      push Not at hgt
      have hinc : ∀ m : ℕ, (hm : r.1 + m < k) →
          r.1 + m + 1 ≤ (wedgeEmb (topWedgeIdx g k hkg) ⟨r.1 + m, hm⟩).1 := fun m ↦ by
        induction m with
        | zero => intro _; exact hgt
        | succ m ihm =>
          intro hm
          have h1 := ihm (by omega)
          have h2 : wedgeEmb (topWedgeIdx g k hkg) ⟨r.1 + m, by omega⟩ <
              wedgeEmb (topWedgeIdx g k hkg) ⟨r.1 + m + 1, hm⟩ :=
            (wedgeEmb _).strictMono (Fin.mk_lt_mk.mpr (by omega))
          exact Nat.succ_le_of_lt (lt_of_le_of_lt h1 h2)
      have hlast := hinc (k - 1 - r.1) (by omega)
      have hlt_last := hlt ⟨r.1 + (k - 1 - r.1), by omega⟩
      omega
    omega
  constructor
  · rw [hrew I, hrew (topWedgeIdx g k hkg)]
    refine Finset.prod_le_prod₀ (fun r _ ↦ (hd_pos _).le) fun r _ ↦ hd_anti ?_
    change (wedgeEmb (topWedgeIdx g k hkg) r).1 ≤ (wedgeEmb I r).1
    rw [htop_emb r]
    exact hle_val I r
  · intro hne
    have hsec_emb : ∀ r : Fin k,
        (wedgeEmb (secondWedgeIdx g k hk1 hkg) r).1 = if r.1 < k - 1 then r.1 else k := by
      let gFun : Fin k → Fin (2 * g) := fun r ↦
        ⟨if r.1 < k - 1 then r.1 else k, by split_ifs <;> omega⟩
      have hg_mono : StrictMono gFun := fun a b hab ↦ by
        change (if a.1 < k - 1 then a.1 else k) < (if b.1 < k - 1 then b.1 else k)
        split_ifs <;> omega
      have hg_mem : ∀ r : Fin k, gFun r ∈ (secondWedgeIdx g k hk1 hkg).1 := fun r ↦ by
        simp only [secondWedgeIdx, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton,
          mem_topWedgeIdx_iff, gFun]
        split_ifs with hr
        · left; exact ⟨fun h ↦ by have := Fin.mk.inj h; omega, by omega⟩
        · right; rfl
      have huniq : ⇑((secondWedgeIdx g k hk1 hkg).1.orderEmbOfFin
          (secondWedgeIdx g k hk1 hkg).2) = gFun :=
        (Finset.orderEmbOfFin_unique (secondWedgeIdx g k hk1 hkg).2 hg_mem hg_mono).symm
      intro r
      have hr : wedgeEmb (secondWedgeIdx g k hk1 hkg) r = gFun r := congrFun huniq r
      rw [hr]
    have hlast_ge : k ≤ (wedgeEmb I ⟨k - 1, by omega⟩).1 := by
      by_contra hlt
      push Not at hlt
      have hsub : I.1 ⊆ (topWedgeIdx g k hkg).1 := fun x hx ↦ by
        obtain ⟨r, rfl⟩ : x ∈ Set.range (wedgeEmb I) := by rw [range_wedgeEmb]; exact hx
        rw [mem_topWedgeIdx_iff]
        have hle : wedgeEmb I r ≤ wedgeEmb I ⟨k - 1, by omega⟩ :=
          (wedgeEmb I).monotone (Fin.mk_le_mk.mpr (by omega))
        exact lt_of_le_of_lt hle hlt
      exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub
        (by rw [I.2, (topWedgeIdx g k hkg).2])))
    rw [hrew I, hrew (secondWedgeIdx g k hk1 hkg)]
    refine Finset.prod_le_prod₀ (fun r _ ↦ (hd_pos _).le) fun r _ ↦ hd_anti ?_
    change (wedgeEmb (secondWedgeIdx g k hk1 hkg) r).1 ≤ (wedgeEmb I r).1
    rw [hsec_emb r]
    split_ifs with hr
    · exact hle_val I r
    · have hr_eq : r = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; have := r.2; omega)
      rw [hr_eq]
      exact hlast_ge

private lemma wedgeFundOp_diagonal_singularValues_zero_and_one {g k : ℕ} (hk1 : 1 ≤ k)
    (hkg : k ≤ g) {d : Fin (2 * g) → ℝ} (hd_pos : ∀ i, 0 < d i) (hd_anti : Antitone d)
    (hD_symp : IsSympMat g (Matrix.diagonal d)) :
    (wedgeFundOp hkg (Matrix.diagonal d) hD_symp).singularValues 0 =
        ∏ i ∈ (topWedgeIdx g k hkg).1, d i ∧
      (wedgeFundOp hkg (Matrix.diagonal d) hD_symp).singularValues 1 =
        ∏ i ∈ (secondWedgeIdx g k hk1 hkg).1, d i := by
  let D := Matrix.diagonal d
  let DW := wedgeFundOp hkg D hD_symp
  let e0 : wedgeFund g k hkg :=
    ⟨wedgeBasis g k (topWedgeIdx g k hkg), topWedgeBasis_mem_wedgeFund hkg⟩
  let e1 : wedgeFund g k hkg :=
    ⟨wedgeBasis g k (secondWedgeIdx g k hk1 hkg), secondWedgeBasis_mem_wedgeFund hk1 hkg⟩
  let lam0 : ℝ := ∏ i ∈ (topWedgeIdx g k hkg).1, d i
  let lam1 : ℝ := ∏ i ∈ (secondWedgeIdx g k hk1 hkg).1, d i
  have hlam0_pos : 0 < lam0 := Finset.prod_pos fun i _ ↦ hd_pos i
  have hlam1_pos : 0 < lam1 := Finset.prod_pos fun i _ ↦ hd_pos i
  have hlam1_le : lam1 ≤ lam0 :=
    (prod_wedgeIdx_le_top_and_second hk1 hkg hd_pos hd_anti (secondWedgeIdx g k hk1 hkg)).1
  have hDWe0 : DW e0 = lam0 • e0 := Subtype.ext (wedgeOp_diagonal_apply_basis g k d _)
  have hDWe1 : DW e1 = lam1 • e1 := Subtype.ext (wedgeOp_diagonal_apply_basis g k d _)
  have hDW_sym : DW.IsSymmetric := fun x y ↦ by
    rw [← LinearMap.adjoint_inner_left, wedgeFundOp_adjoint]
    change ⟪wedgeOp g k D x.1, y.1⟫_ℝ = ⟪wedgeOp g k Dᵀ x.1, y.1⟫_ℝ
    rw [Matrix.diagonal_transpose]
  have hDW_adj : LinearMap.adjoint DW = DW := LinearMap.IsSymmetric.adjoint_eq hDW_sym
  let W0 : Submodule ℝ (wedgeFund g k hkg) := (Submodule.span ℝ {e0})ᗮ
  have hDW_W0 : ∀ x ∈ W0, DW x ∈ W0 := fun x hx ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hx ⊢
    rw [hDW_sym, hDWe0, real_inner_smul_right, hx, mul_zero]
  have he1_mem_W0 : e1 ∈ W0 := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    change ⟪wedgeBasis g k (secondWedgeIdx g k hk1 hkg),
      wedgeBasis g k (topWedgeIdx g k hkg)⟫_ℝ = 0
    rw [orthonormal_iff_ite.mp (wedgeBasis g k).orthonormal]
    simp [secondWedgeIdx_ne_topWedgeIdx hk1 hkg]
  have hcoordD : ∀ (v : WedgeSpace g k) (I : WedgeIdx g k),
      (wedgeOp g k D v) I = (∏ i ∈ I.1, d i) * v I := fun v I ↦ by
    rw [wedgeOp_apply_coord, wedgeMat_diagonal, Finset.sum_eq_single I]
    · simp
    · intro J _ hJI; simp [hJI.symm]
    · intro h; exact (h (Finset.mem_univ I)).elim
  have hnorm_W0 : ∀ x : wedgeFund g k hkg,
      x ∈ W0 → ‖DW x‖ ≤ lam1 * ‖x‖ := fun x hx ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hx
    have hx0 : x.1 (topWedgeIdx g k hkg) = 0 := by
      have h : ⟪wedgeBasis g k (topWedgeIdx g k hkg), x.1⟫_ℝ = 0 := hx
      simpa only [wedgeBasis_def, EuclideanSpace.basisFun_inner] using h
    have hsq : ‖DW x‖ ^ 2 ≤ (lam1 * ‖x‖) ^ 2 := by
      rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      change ⟪wedgeOp g k D x.1, wedgeOp g k D x.1⟫_ℝ ≤ lam1 ^ 2 * ⟪x.1, x.1⟫_ℝ
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun I _ ↦ ?_
      rw [hcoordD]
      by_cases hI : I = topWedgeIdx g k hkg
      · subst hI; simp [hx0]
      · have hle := (prod_wedgeIdx_le_top_and_second hk1 hkg hd_pos hd_anti I).2 hI
        have hpos : 0 ≤ ∏ i ∈ I.1, d i := Finset.prod_nonneg fun i _ ↦ (hd_pos i).le
        have hsq_le : (∏ i ∈ I.1, d i) ^ 2 ≤ lam1 ^ 2 := pow_le_pow_left₀ hpos hle 2
        nlinarith [sq_nonneg (x.1 I)]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hlam1_pos.le (norm_nonneg _))
      two_ne_zero).mp hsq
  let DW0 : W0 →ₗ[ℝ] W0 := DW.restrict hDW_W0
  have hDW0_sym : DW0.IsSymmetric := fun x y ↦ hDW_sym x.1 y.1
  let m : ℕ := Module.finrank ℝ W0
  have hm_pos : 0 < m := by
    have he1_ne : (⟨e1, he1_mem_W0⟩ : W0) ≠ 0 := fun h ↦ by
      have hn : ‖e1‖ = 1 := (wedgeBasis g k).orthonormal.1 _
      have h0 : e1 = 0 := congrArg Subtype.val h
      rw [h0, norm_zero] at hn; norm_num at hn
    exact Module.finrank_pos_iff.mpr ⟨⟨⟨e1, he1_mem_W0⟩, 0, he1_ne⟩⟩
  let b0 := hDW0_sym.eigenvectorBasis (rfl : Module.finrank ℝ W0 = m)
  let μ0 := hDW0_sym.eigenvalues (rfl : Module.finrank ℝ W0 = m)
  have hDW0_ev : ∀ j : Fin m, DW (b0 j).1 = μ0 j • (b0 j).1 := fun j ↦ by
    have h := congrArg Subtype.val
      (hDW0_sym.apply_eigenvectorBasis (rfl : Module.finrank ℝ W0 = m) j)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h
    exact h
  have hμ0_nonneg : ∀ j : Fin m, 0 ≤ μ0 j := fun j ↦ by
    have hnn : 0 ≤ ⟪(b0 j).1.1, wedgeOp g k D (b0 j).1.1⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      refine Finset.sum_nonneg fun I _ ↦ ?_
      rw [hcoordD]
      have hpos : 0 ≤ ∏ i ∈ I.1, d i := Finset.prod_nonneg fun i _ ↦ (hd_pos i).le
      nlinarith [sq_nonneg ((b0 j).1.1 I)]
    have hnorm1 : ⟪(b0 j).1, (b0 j).1⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq]; change ‖b0 j‖ ^ 2 = 1; rw [b0.orthonormal.1 j, one_pow]
    change 0 ≤ ⟪(b0 j).1, DW (b0 j).1⟫_ℝ at hnn
    rwa [hDW0_ev j, real_inner_smul_right, hnorm1, mul_one] at hnn
  have hμ0_le : ∀ j : Fin m, μ0 j ≤ lam1 := fun j ↦ by
    have hnorm1 : ‖(b0 j).1‖ = 1 := b0.orthonormal.1 j
    have hle := hnorm_W0 (b0 j).1 (b0 j).2
    rw [hDW0_ev j, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hμ0_nonneg j),
      hnorm1, mul_one, mul_one] at hle
    exact hle
  have hμ0_zero_eq : μ0 ⟨0, hm_pos⟩ = lam1 := by
    refine le_antisymm (hμ0_le _) ?_
    let u : W0 := ⟨e1, he1_mem_W0⟩
    let c : Fin m → ℝ := fun j ↦ ⟪b0 j, u⟫_ℝ
    have hu : u = ∑ j : Fin m, c j • b0 j := (b0.sum_repr' u).symm
    have hDWu : DW0 u = ∑ j : Fin m, (μ0 j * c j) • b0 j := by
      conv_lhs => rw [hu]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul]
      apply Subtype.ext
      change c j • DW (b0 j).1 = (μ0 j * c j) • (b0 j).1
      rw [hDW0_ev j, smul_smul, mul_comm]
    have hinner_u : ⟪u, DW0 u⟫_ℝ = lam1 := by
      change ⟪e1, DW e1⟫_ℝ = lam1
      rw [hDWe1, real_inner_smul_right, real_inner_self_eq_norm_sq]
      have hn : ‖e1‖ = 1 := (wedgeBasis g k).orthonormal.1 _
      rw [hn, one_pow, mul_one]
    have hlhs : ⟪u, DW0 u⟫_ℝ = ∑ j : Fin m, μ0 j * c j ^ 2 := by
      rw [hDWu, hu, sum_inner]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [real_inner_smul_left, real_inner_smul_right,
          orthonormal_iff_ite.mp b0.orthonormal j j]
        simp only [↓reduceIte, mul_one]; ring
      · intro l _ hlj
        rw [real_inner_smul_left, real_inner_smul_right,
          orthonormal_iff_ite.mp b0.orthonormal j l]
        simp [Ne.symm hlj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    have hsum1 : ∑ j : Fin m, c j ^ 2 = 1 := by
      have hn : ⟪u, u⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq]
        change ‖wedgeBasis g k (secondWedgeIdx g k hk1 hkg)‖ ^ 2 = 1
        rw [(wedgeBasis g k).orthonormal.1 _, one_pow]
      rw [← hn, hu, sum_inner]
      symm
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [real_inner_smul_left, real_inner_smul_right,
          orthonormal_iff_ite.mp b0.orthonormal j j]
        simp only [↓reduceIte, mul_one]; ring
      · intro l _ hlj
        rw [real_inner_smul_left, real_inner_smul_right,
          orthonormal_iff_ite.mp b0.orthonormal j l]
        simp [Ne.symm hlj]
      · intro h; exact (h (Finset.mem_univ j)).elim
    rw [← hinner_u, hlhs]
    calc ∑ j : Fin m, μ0 j * c j ^ 2
        ≤ ∑ j : Fin m, μ0 ⟨0, hm_pos⟩ * c j ^ 2 :=
          Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (hDW0_sym.eigenvalues_antitone rfl (Nat.zero_le j.1))
              (sq_nonneg _)
      _ = μ0 ⟨0, hm_pos⟩ := by rw [← Finset.mul_sum, hsum1, mul_one]
  let vecs : Fin (m + 1) → wedgeFund g k hkg := Fin.cons e0 (fun j ↦ (b0 j).1)
  let vals : Fin (m + 1) → ℝ := Fin.cons (lam0 ^ 2) (fun j ↦ (μ0 j) ^ 2)
  have hvecs_orth : Orthonormal ℝ vecs := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun j' ↦ ?_) j) i
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp only [vecs, Fin.cons_zero, ↓reduceIte, real_inner_self_eq_norm_sq]
        change ‖wedgeBasis g k (topWedgeIdx g k hkg)‖ ^ 2 = 1
        rw [(wedgeBasis g k).orthonormal.1 _, one_pow]
      · simp only [vecs, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (b0 j').2
    · simp only [vecs, Fin.cons_succ, Fin.cons_zero, Fin.succ_ne_zero, ↓reduceIte]
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (b0 i').2
    · simp only [vecs, Fin.cons_succ, Fin.succ_inj]
      exact orthonormal_iff_ite.mp b0.orthonormal i' j'
  have hdim_W : Module.finrank ℝ (wedgeFund g k hkg) = m + 1 := by
    have hsp : Module.finrank ℝ (Submodule.span ℝ {e0}) = 1 := by
      have he0_ne : e0 ≠ 0 := fun h ↦ by
        have hn : ‖e0‖ = 1 := (wedgeBasis g k).orthonormal.1 _
        rw [h, norm_zero] at hn; norm_num at hn
      exact finrank_span_singleton he0_ne
    have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {e0})
    rw [hsp] at hadd
    change 1 + m = Module.finrank ℝ (wedgeFund g k hkg) at hadd
    omega
  let bW : OrthonormalBasis (Fin (m + 1)) ℝ (wedgeFund g k hkg) :=
    OrthonormalBasis.mkOfOrthogonalEqBot hvecs_orth (by
      rw [Submodule.orthogonal_eq_bot_iff]
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_eq_card hvecs_orth.linearIndependent, Fintype.card_fin, hdim_W])
  have hvals_anti : Antitone vals := by
    intro i j
    refine Fin.cases (fun _ ↦ ?_) (fun i' ↦ Fin.cases (fun hij ↦ ?_) (fun j' hij ↦ ?_) j) i
    · refine Fin.cases (le_refl _) (fun j' ↦ ?_) j
      exact pow_le_pow_left₀ (hμ0_nonneg j') ((hμ0_le j').trans hlam1_le) 2
    · exact (Nat.not_succ_le_zero i'.1 hij).elim
    · exact pow_le_pow_left₀ (hμ0_nonneg j')
        (hDW0_sym.eigenvalues_antitone rfl (Fin.succ_le_succ_iff.mp hij)) 2
  have heig : ∀ i : Fin (m + 1), (LinearMap.adjoint DW ∘ₗ DW) (bW i) = vals i • bW i := by
    intro i
    have hbWi : bW i = vecs i := by simp [bW]
    rw [hbWi, hDW_adj, LinearMap.comp_apply]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [vecs, vals, Fin.cons_zero, hDWe0, map_smul, smul_smul, sq]
    · simp only [vecs, vals, Fin.cons_succ, hDW0_ev j, map_smul, smul_smul, sq]
  have hsq0 := DW.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis bW hvals_anti heig
    ⟨0, by omega⟩
  have hsq1 := DW.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis bW hvals_anti heig
    (Fin.succ ⟨0, hm_pos⟩)
  constructor
  · exact (sq_eq_sq₀ (DW.singularValues_nonneg _) hlam0_pos.le).mp (by simpa [vals] using hsq0)
  · simp only [vals, Fin.cons_succ, hμ0_zero_eq, Fin.val_succ, zero_add] at hsq1
    exact (sq_eq_sq₀ (DW.singularValues_nonneg _) hlam1_pos.le).mp hsq1

/-- Top two singular values of `wedgeFundOp hk A hA` for `A ∈ Sp(2g, ℝ)` (`1 ≤ k ≤ g`):
`σ₀ = ∏_{i < k} σ_i(A)` and `σ₁ = (∏_{i < k - 1} σ_i(A)) · σ_k(A)`. -/
theorem wedgeFundOp_singularValues_zero_and_one {g k : ℕ} (hk1 : 1 ≤ k) (hkg : k ≤ g)
    {A : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ} (hA : IsSympMat g A) :
    (wedgeFundOp hkg A hA).singularValues 0 =
        ∏ i : Fin k, (euclidOp g A).singularValues i ∧
      (wedgeFundOp hkg A hA).singularValues 1 =
        (∏ i : Fin (k - 1), (euclidOp g A).singularValues i) *
          (euclidOp g A).singularValues k := by
  obtain ⟨U, V, d, hU_symp, hU_orth, hV_symp, hV_orth, hd_pos, hd_anti, hd_rev, hA_eq, hd_sv⟩ :=
    exists_symplectic_svd hA
  let D := Matrix.diagonal d
  have hD_symp : IsSympMat g D := isSympMat_diagonal_reciprocal fun i ↦ by
    rw [hd_rev, mul_inv_cancel₀ (hd_pos i).ne']
  have hfac : wedgeFundOp hkg A hA =
      (wedgeFundOrthoEquiv hkg hU_symp hU_orth : wedgeFund g k hkg →ₗ[ℝ] _) ∘ₗ
        wedgeFundOp hkg D hD_symp ∘ₗ
        (wedgeFundOrthoEquiv hkg hV_symp hV_orth : wedgeFund g k hkg →ₗ[ℝ] _) := by
    apply LinearMap.ext; intro x; apply Subtype.ext
    change wedgeOp g k A x.1 = wedgeOp g k U (wedgeOp g k D (wedgeOp g k V x.1))
    rw [hA_eq, wedgeOp_mul, wedgeOp_mul]; rfl
  have hsv_eq : (wedgeFundOp hkg A hA).singularValues =
      (wedgeFundOp hkg D hD_symp).singularValues := by
    rw [hfac, LinearMap.singularValues_linearIsometryEquiv_comp,
      LinearMap.singularValues_comp_linearIsometryEquiv]
  rw [hsv_eq]
  obtain ⟨hsv0, hsv1⟩ :=
    wedgeFundOp_diagonal_singularValues_zero_and_one hk1 hkg hd_pos hd_anti hD_symp
  constructor
  · rw [hsv0]
    have himg : (topWedgeIdx g k hkg).1 =
        Finset.univ.image (fun i : Fin k ↦ (⟨i.1, by omega⟩ : Fin (2 * g))) := by
      ext x
      simp only [mem_topWedgeIdx_iff, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩, fun ⟨i, hi⟩ ↦ by rw [← hi]; exact i.2⟩
    rw [himg, Finset.prod_image (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))]
    refine Finset.prod_congr rfl fun i _ ↦ hd_sv _
  · rw [hsv1]
    have himg : (secondWedgeIdx g k hk1 hkg).1 =
        insert (⟨k, by omega⟩ : Fin (2 * g))
          (Finset.univ.image (fun i : Fin (k - 1) ↦ (⟨i.1, by omega⟩ : Fin (2 * g)))) := by
      ext x
      simp only [secondWedgeIdx, Finset.mem_union, Finset.mem_erase, Finset.mem_singleton,
        mem_topWedgeIdx_iff, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h1, h2⟩ | rfl)
        · right
          have hlt : x.1 < k - 1 := by
            have : x.1 ≠ k - 1 := fun h ↦ h1 (Fin.ext h); omega
          exact ⟨⟨x.1, hlt⟩, rfl⟩
        · left; rfl
      · rintro (rfl | ⟨i, rfl⟩)
        · right; rfl
        · left; exact ⟨fun h ↦ by have := Fin.mk.inj h; omega, by dsimp; omega⟩
    have hnot : (⟨k, by omega⟩ : Fin (2 * g)) ∉
        Finset.univ.image (fun i : Fin (k - 1) ↦ (⟨i.1, by omega⟩ : Fin (2 * g))) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i h; have := Fin.mk.inj h; omega
    rw [himg, Finset.prod_insert hnot,
      Finset.prod_image (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h)), mul_comm]
    congr 1
    · refine Finset.prod_congr rfl fun i _ ↦ hd_sv _
    · exact hd_sv ⟨k, by omega⟩

end FundamentalRep

/-! ### 2. Symplectic contraction vanishes on `wedgeFund` -/

section SymplecticContraction

/-- Map inserting the symplectic pair `(p, rev p)` after the `k` elements of `J`. -/
def insertPairFun {g k : ℕ} (J : WedgeIdx g k) (p : Fin g) : Fin (k + 2) → Fin (2 * g) :=
  fun r ↦
    if h1 : r.1 < k then wedgeEmb J ⟨r.1, h1⟩
    else if r.1 = k then ⟨p.1, by omega⟩
    else (⟨p.1, by omega⟩ : Fin (2 * g)).rev

lemma insertPairFun_def {g k : ℕ} (J : WedgeIdx g k) (p : Fin g) (r : Fin (k + 2)) :
    insertPairFun J p r =
      if h1 : r.1 < k then wedgeEmb J ⟨r.1, h1⟩
      else if r.1 = k then ⟨p.1, by omega⟩
      else (⟨p.1, by omega⟩ : Fin (2 * g)).rev := rfl

lemma insertPairFun_injective {g k : ℕ} (J : WedgeIdx g k) (p : Fin g)
    (hp1 : (⟨p.1, by omega⟩ : Fin (2 * g)) ∉ J.1)
    (hp2 : (⟨p.1, by omega⟩ : Fin (2 * g)).rev ∉ J.1) :
    Function.Injective (insertPairFun J p) := by
  have hip_ne :
      (⟨p.1, by omega⟩ : Fin (2 * g)) ≠ (⟨p.1, by omega⟩ : Fin (2 * g)).rev := by
    intro h; have := congrArg Fin.val h; simp [Fin.val_rev] at this; omega
  intro r₁ r₂ heq
  simp only [insertPairFun_def] at heq
  by_cases h1 : r₁.1 < k <;> by_cases h2 : r₂.1 < k
  · simp only [h1, h2, ↓reduceDIte] at heq
    have := (wedgeEmb J).injective heq
    exact Fin.ext (Fin.mk.inj this)
  · simp only [h1, h2, ↓reduceDIte] at heq
    split_ifs at heq
    · exact (hp1 (heq ▸ wedgeEmb_mem J _)).elim
    · exact (hp2 (heq ▸ wedgeEmb_mem J _)).elim
  · simp only [h1, h2, ↓reduceDIte] at heq
    split_ifs at heq
    · exact (hp1 (heq.symm ▸ wedgeEmb_mem J _)).elim
    · exact (hp2 (heq.symm ▸ wedgeEmb_mem J _)).elim
  · simp only [h1, h2, ↓reduceDIte] at heq
    by_cases e1 : r₁.1 = k <;> by_cases e2 : r₂.1 = k
    · exact Fin.ext (by omega)
    · simp only [e1, e2, ↓reduceIte] at heq; exact (hip_ne heq).elim
    · simp only [e1, e2, ↓reduceIte] at heq; exact (hip_ne heq.symm).elim
    · exact Fin.ext (by omega)

/-- The `(k + 2)`-subset obtained by adjoining `{p, rev p}` to `J`. -/
def insertPairIdx {g k : ℕ} (J : WedgeIdx g k) (p : Fin g)
    (hp : (⟨p.1, by omega⟩ : Fin (2 * g)) ∉ J.1 ∧
      (⟨p.1, by omega⟩ : Fin (2 * g)).rev ∉ J.1) : WedgeIdx g (k + 2) :=
  ⟨Finset.univ.image (insertPairFun J p), by
    rw [Finset.card_image_of_injective _ (insertPairFun_injective J p hp.1 hp.2),
      Finset.card_univ, Fintype.card_fin]⟩

lemma mem_insertPairIdx_iff {g k : ℕ} (J : WedgeIdx g k) (p : Fin g)
    (hp : (⟨p.1, by omega⟩ : Fin (2 * g)) ∉ J.1 ∧
      (⟨p.1, by omega⟩ : Fin (2 * g)).rev ∉ J.1) (x : Fin (2 * g)) :
    x ∈ (insertPairIdx J p hp).1 ↔
      x ∈ J.1 ∨ x = ⟨p.1, by omega⟩ ∨ x = (⟨p.1, by omega⟩ : Fin (2 * g)).rev := by
  simp only [insertPairIdx, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, rfl⟩
    simp only [insertPairFun_def]
    split_ifs
    · left; exact wedgeEmb_mem J _
    · right; left; rfl
    · right; right; rfl
  · rintro (hx | rfl | rfl)
    · obtain ⟨r, rfl⟩ : x ∈ Set.range (wedgeEmb J) := by rw [range_wedgeEmb]; exact hx
      exact ⟨⟨r.1, by omega⟩, by simp [insertPairFun_def, r.2]⟩
    · exact ⟨⟨k, by omega⟩, by simp [insertPairFun_def]⟩
    · exact ⟨⟨k + 1, by omega⟩, by simp [insertPairFun_def]⟩

lemma insertPairFun_mem_range {g k : ℕ} (J : WedgeIdx g k) (p : Fin g)
    (hp : (⟨p.1, by omega⟩ : Fin (2 * g)) ∉ J.1 ∧
      (⟨p.1, by omega⟩ : Fin (2 * g)).rev ∉ J.1) (r : Fin (k + 2)) :
    ∃ s : Fin (k + 2), wedgeEmb (insertPairIdx J p hp) s = insertPairFun J p r := by
  have hr : insertPairFun J p r ∈ Set.range (wedgeEmb (insertPairIdx J p hp)) := by
    rw [range_wedgeEmb]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
  exact hr

/-- Unique permutation sorting `insertPairFun J p` into `wedgeEmb (insertPairIdx J p hp)`. -/
noncomputable def insertPairPerm {g k : ℕ} (J : WedgeIdx g k) (p : Fin g)
    (hp : (⟨p.1, by omega⟩ : Fin (2 * g)) ∉ J.1 ∧
      (⟨p.1, by omega⟩ : Fin (2 * g)).rev ∉ J.1) : Equiv.Perm (Fin (k + 2)) :=
  Equiv.ofBijective (fun r ↦ Classical.choose (insertPairFun_mem_range J p hp r))
    (Finite.injective_iff_bijective.mp fun r₁ r₂ h ↦
      insertPairFun_injective J p hp.1 hp.2 (by
        rw [← Classical.choose_spec (insertPairFun_mem_range J p hp r₁),
          ← Classical.choose_spec (insertPairFun_mem_range J p hp r₂), h]))

lemma wedgeEmb_insertPairPerm {g k : ℕ} (J : WedgeIdx g k) (p : Fin g)
    (hp : (⟨p.1, by omega⟩ : Fin (2 * g)) ∉ J.1 ∧
      (⟨p.1, by omega⟩ : Fin (2 * g)).rev ∉ J.1) (r : Fin (k + 2)) :
    wedgeEmb (insertPairIdx J p hp) (insertPairPerm J p hp r) = insertPairFun J p r :=
  Classical.choose_spec (insertPairFun_mem_range J p hp r)

/-- Sign `±1` associated with adjoining the symplectic pair `(p, rev p)` to `J`. -/
noncomputable def pairSign {g k : ℕ} (J : WedgeIdx g k) (p : Fin g)
    (hp : (⟨p.1, by omega⟩ : Fin (2 * g)) ∉ J.1 ∧
      (⟨p.1, by omega⟩ : Fin (2 * g)).rev ∉ J.1) : ℝ :=
  ((Equiv.Perm.sign (insertPairPerm J p hp) : ℤ) : ℝ)

lemma pairSign_def {g k : ℕ} (J : WedgeIdx g k) (p : Fin g)
    (hp : (⟨p.1, by omega⟩ : Fin (2 * g)) ∉ J.1 ∧
      (⟨p.1, by omega⟩ : Fin (2 * g)).rev ∉ J.1) :
    pairSign J p hp = ((Equiv.Perm.sign (insertPairPerm J p hp) : ℤ) : ℝ) := rfl

lemma pairSign_sq {g k : ℕ} (J : WedgeIdx g k) (p : Fin g)
    (hp : (⟨p.1, by omega⟩ : Fin (2 * g)) ∉ J.1 ∧
      (⟨p.1, by omega⟩ : Fin (2 * g)).rev ∉ J.1) :
    pairSign J p hp * pairSign J p hp = 1 := by
  unfold pairSign
  rcases Int.units_eq_one_or (Equiv.Perm.sign (insertPairPerm J p hp)) with h | h <;> simp [h]

/-- Symplectic contraction linear functional along a `k`-index `J`. -/
noncomputable def wedgePairSum (g k : ℕ) (J : WedgeIdx g k) :
    WedgeSpace g (k + 2) →ₗ[ℝ] ℝ where
  toFun w := ∑ p : Fin g,
    if hp : (⟨p.1, by omega⟩ : Fin (2 * g)) ∉ J.1 ∧
        (⟨p.1, by omega⟩ : Fin (2 * g)).rev ∉ J.1
    then pairSign J p hp * w (insertPairIdx J p hp) else 0
  map_add' u v := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with hp
    · simp only [PiLp.add_apply]; ring
    · simp
  map_smul' c u := by
    rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs with hp
    · simp only [PiLp.smul_apply, smul_eq_mul]; ring
    · simp

@[simp] lemma wedgePairSum_apply (g k : ℕ) (J : WedgeIdx g k) (w : WedgeSpace g (k + 2)) :
    wedgePairSum g k J w = ∑ p : Fin g,
      if hp : (⟨p.1, by omega⟩ : Fin (2 * g)) ∉ J.1 ∧
          (⟨p.1, by omega⟩ : Fin (2 * g)).rev ∉ J.1
      then pairSign J p hp * w (insertPairIdx J p hp) else 0 := rfl

/-- Symplectic contraction vanishes identically on `wedgeFund g (k + 2)`. -/
theorem wedgePairSum_eq_zero_of_mem_wedgeFund {g k : ℕ} (hk : k + 2 ≤ g)
    (J : WedgeIdx g k) {w : WedgeSpace g (k + 2)} (hw : w ∈ wedgeFund g (k + 2) hk) :
    wedgePairSum g k J w = 0 := by
  refine Submodule.span_induction (fun x hx ↦ ?_) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun c _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hw
  rcases hx with ⟨A, hA, rfl⟩
  let I0 := topWedgeIdx g (k + 2) hk
  have hcoord : ∀ I : WedgeIdx g (k + 2),
      (wedgeOp g (k + 2) A (wedgeBasis g (k + 2) I0)) I = wedgeMat g (k + 2) A I I0 := fun I ↦ by
    have hi : ∀ x : WedgeSpace g (k + 2),
        x I = ⟪wedgeBasis g (k + 2) I, x⟫_ℝ := fun x ↦ by
      simp only [wedgeBasis_def, EuclideanSpace.basisFun_inner]
    rw [hi, wedgeOp_apply_basis, inner_sum, Finset.sum_eq_single I]
    · rw [real_inner_smul_right, orthonormal_iff_ite.mp (wedgeBasis g (k + 2)).orthonormal]
      simp
    · intro K _ hKI
      rw [real_inner_smul_right, orthonormal_iff_ite.mp (wedgeBasis g (k + 2)).orthonormal]
      simp [Ne.symm hKI]
    · intro h; exact (h (Finset.mem_univ I)).elim
  have hterm : ∀ p : Fin g,
      (if hp : (⟨p.1, by omega⟩ : Fin (2 * g)) ∉ J.1 ∧
          (⟨p.1, by omega⟩ : Fin (2 * g)).rev ∉ J.1
        then pairSign J p hp *
          (wedgeOp g (k + 2) A (wedgeBasis g (k + 2) I0)) (insertPairIdx J p hp)
        else 0) = (A.submatrix (insertPairFun J p) (wedgeEmb I0)).det := fun p ↦ by
    split_ifs with hp
    · rw [hcoord, wedgeMat_apply]
      have hsub : A.submatrix (insertPairFun J p) (wedgeEmb I0) =
          (A.submatrix (wedgeEmb (insertPairIdx J p hp)) (wedgeEmb I0)).submatrix
            (insertPairPerm J p hp) id := by
        ext r s
        simp only [Matrix.submatrix_apply, id_eq, wedgeEmb_insertPairPerm]
      rw [hsub, Matrix.det_permute, pairSign]
    · symm
      rw [not_and_or, not_not, not_not] at hp
      rcases hp with hp1 | hp2
      · obtain ⟨r, hr⟩ : (⟨p.1, by omega⟩ : Fin (2 * g)) ∈ Set.range (wedgeEmb J) := by
          rw [range_wedgeEmb]; exact hp1
        have hne : (⟨r.1, by omega⟩ : Fin (k + 2)) ≠ ⟨k, by omega⟩ := by
          intro h; have := Fin.mk.inj h; omega
        refine Matrix.det_zero_of_row_eq hne (funext fun s ↦ ?_)
        simp only [Matrix.submatrix_apply, insertPairFun_def, r.2, lt_irrefl k,
          ↓reduceDIte, ↓reduceIte, hr]
      · obtain ⟨r, hr⟩ :
            (⟨p.1, by omega⟩ : Fin (2 * g)).rev ∈ Set.range (wedgeEmb J) := by
          rw [range_wedgeEmb]; exact hp2
        have hne : (⟨r.1, by omega⟩ : Fin (k + 2)) ≠ ⟨k + 1, by omega⟩ := by
          intro h; have := Fin.mk.inj h; omega
        refine Matrix.det_zero_of_row_eq hne (funext fun s ↦ ?_)
        have hnlt : ¬ (k + 1 < k) := by omega
        have hneq : k + 1 ≠ k := by omega
        simp only [Matrix.submatrix_apply, insertPairFun_def, r.2, hnlt, hneq,
          ↓reduceDIte, ↓reduceIte, hr]
  rw [wedgePairSum_apply]
  refine (Finset.sum_congr rfl fun p _ ↦ hterm p).trans ?_
  let sw : Equiv.Perm (Fin (k + 2)) := Equiv.swap ⟨k, by omega⟩ ⟨k + 1, by omega⟩
  have hsw_ne : (⟨k, by omega⟩ : Fin (k + 2)) ≠ ⟨k + 1, by omega⟩ := by
    intro h; have := Fin.mk.inj h; omega
  have hsw_sign : Equiv.Perm.sign sw = -1 := Equiv.Perm.sign_swap hsw_ne
  have hdouble : (2 : ℝ) * ∑ p : Fin g, (A.submatrix (insertPairFun J p) (wedgeEmb I0)).det =
      ∑ σ : Equiv.Perm (Fin (k + 2)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          (∏ r : Fin k, A (wedgeEmb J r) (wedgeEmb I0 (σ.symm ⟨r.1, by omega⟩))) *
          stdSympForm g (A *ᵥ Pi.single (wedgeEmb I0 (σ.symm ⟨k, by omega⟩)) 1)
            (A *ᵥ Pi.single (wedgeEmb I0 (σ.symm ⟨k + 1, by omega⟩)) 1) := by
    have hdet_sum : ∀ p : Fin g, (A.submatrix (insertPairFun J p) (wedgeEmb I0)).det =
        ∑ σ : Equiv.Perm (Fin (k + 2)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            (∏ r : Fin k, A (wedgeEmb J r) (wedgeEmb I0 (σ.symm ⟨r.1, by omega⟩))) *
            (A ⟨p.1, by omega⟩ (wedgeEmb I0 (σ.symm ⟨k, by omega⟩)) *
              A (⟨p.1, by omega⟩ : Fin (2 * g)).rev
                (wedgeEmb I0 (σ.symm ⟨k + 1, by omega⟩))) := by
      intro p
      rw [← Matrix.det_transpose, Matrix.det_apply']
      refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin (k + 2)))) _ _ fun σ ↦ ?_
      simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Matrix.transpose_apply,
        Matrix.submatrix_apply]
      rw [mul_assoc]
      congr 1
      have hsplit : ∀ f : Fin (k + 2) → ℝ, ∏ r : Fin (k + 2), f r =
            (∏ r : Fin k, f ⟨r.1, by omega⟩) *
              (f ⟨k, by omega⟩ * f ⟨k + 1, by omega⟩) := by
        intro f
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, mul_assoc]
        rfl
      rw [hsplit]
      congr 1
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        simp [insertPairFun_def, r.2, Equiv.Perm.inv_def]
      · simp [insertPairFun_def, Equiv.Perm.inv_def]
    simp_rw [hdet_sum]
    rw [Finset.sum_comm]
    have hpair : ∀ F : Equiv.Perm (Fin (k + 2)) → ℝ,
        (2 : ℝ) * ∑ σ : Equiv.Perm (Fin (k + 2)), F σ =
          ∑ σ : Equiv.Perm (Fin (k + 2)), (F σ + F (sw * σ)) := fun F ↦ by
      rw [two_mul, Finset.sum_add_distrib]
      congr 1
      exact (Fintype.sum_equiv (Equiv.mulLeft sw) _ _ fun _ ↦ rfl).symm
    rw [hpair]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hsign_sw :
        (((Equiv.Perm.sign (sw * σ) : ℤ) : ℝ)) = -(((Equiv.Perm.sign σ : ℤ) : ℝ)) := by
      rw [map_mul, hsw_sign]; simp
    have hsw_lt : ∀ r : Fin k,
        (sw * σ).symm ⟨r.1, by omega⟩ = σ.symm ⟨r.1, by omega⟩ := fun r ↦ by
      have h1 : (⟨r.1, by omega⟩ : Fin (k + 2)) ≠ ⟨k, by omega⟩ := by
        intro h; have := Fin.mk.inj h; omega
      have h2 : (⟨r.1, by omega⟩ : Fin (k + 2)) ≠ ⟨k + 1, by omega⟩ := by
        intro h; have := Fin.mk.inj h; omega
      change σ.symm (sw.symm ⟨r.1, by omega⟩) = _
      simp [sw, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hsw_k : (sw * σ).symm ⟨k, by omega⟩ = σ.symm ⟨k + 1, by omega⟩ := by
      change σ.symm (sw.symm ⟨k, by omega⟩) = _
      simp [sw]
    have hsw_k1 : (sw * σ).symm ⟨k + 1, by omega⟩ = σ.symm ⟨k, by omega⟩ := by
      change σ.symm (sw.symm ⟨k + 1, by omega⟩) = _
      simp [sw]
    simp_rw [hsign_sw, hsw_lt, hsw_k, hsw_k1]
    rw [← Finset.sum_add_distrib]
    have hform : ∀ a b : Fin (2 * g),
        stdSympForm g (A *ᵥ Pi.single a 1) (A *ᵥ Pi.single b 1) =
          ∑ p : Fin g, (A ⟨p.1, by omega⟩ a * A (⟨p.1, by omega⟩ : Fin (2 * g)).rev b -
            A (⟨p.1, by omega⟩ : Fin (2 * g)).rev a * A ⟨p.1, by omega⟩ b) := fun a b ↦ by
      rw [stdSympForm_apply, dotProduct]
      simp_rw [stdSympMat_mulVec_apply, Matrix.mulVec_single_one, Matrix.col_apply]
      have hsplit2 : ∀ f : Fin (2 * g) → ℝ,
          ∑ i : Fin (2 * g), f i =
            ∑ p : Fin g, (f ⟨p.1, by omega⟩ + f (⟨p.1, by omega⟩ : Fin (2 * g)).rev) := by
        intro f
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (2 * g) ↦ i.1 < g)]
        rw [Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ _ i₂ _ heq; exact Fin.ext (Fin.mk.inj heq)
          · intro p _; exact ⟨⟨p.1, by omega⟩, by simp [p.2], rfl⟩
          · intro i _; rfl
        · refine Finset.sum_bij (fun i hi ↦ ⟨i.rev.1, by
              have hni : ¬ i.1 < g := (Finset.mem_filter.mp hi).2
              simp [Fin.val_rev]; omega⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro i₁ _ i₂ _ heq
            have hrev : i₁.rev = i₂.rev := Fin.ext (Fin.mk.inj heq)
            rw [← Fin.rev_rev i₁, ← Fin.rev_rev i₂, hrev]
          · intro p _
            refine ⟨(⟨p.1, by omega⟩ : Fin (2 * g)).rev, ?_, ?_⟩
            · simp [Fin.val_rev]; omega
            · ext; simp [Fin.rev_rev]
          · intro i _
            congr 1; ext; simp only [Fin.val_rev]; have := i.2; omega
      rw [hsplit2]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hs1 : stdSympSign g ⟨p.1, by omega⟩ = 1 := by simp [stdSympSign_def, p.2]
      have hs2 : stdSympSign g (⟨p.1, by omega⟩ : Fin (2 * g)).rev = -1 := by
        simp only [stdSympSign_def, Fin.val_rev]
        split_ifs with h
        · exfalso; have := p.2; omega
        · rfl
      rw [hs1, hs2, Fin.rev_rev]; ring
    rw [hform, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hzero : ∑ σ : Equiv.Perm (Fin (k + 2)),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        (∏ r : Fin k, A (wedgeEmb J r) (wedgeEmb I0 (σ.symm ⟨r.1, by omega⟩))) *
        stdSympForm g (A *ᵥ Pi.single (wedgeEmb I0 (σ.symm ⟨k, by omega⟩)) 1)
          (A *ᵥ Pi.single (wedgeEmb I0 (σ.symm ⟨k + 1, by omega⟩)) 1) = 0 := by
    refine Finset.sum_eq_zero fun σ _ ↦ ?_
    rw [(isSympMat_iff_preserves_stdSympForm A).mp hA]
    have ha : (wedgeEmb I0 (σ.symm ⟨k, by omega⟩)).1 < g :=
      lt_of_lt_of_le ((mem_topWedgeIdx_iff hk _).mp (wedgeEmb_mem I0 _)) hk
    have hb : (wedgeEmb I0 (σ.symm ⟨k + 1, by omega⟩)).1 < g :=
      lt_of_lt_of_le ((mem_topWedgeIdx_iff hk _).mp (wedgeEmb_mem I0 _)) hk
    have hform0 : stdSympForm g (Pi.single (wedgeEmb I0 (σ.symm ⟨k, by omega⟩)) 1)
        (Pi.single (wedgeEmb I0 (σ.symm ⟨k + 1, by omega⟩)) 1) = 0 := by
      rw [stdSympForm_apply, Matrix.mulVec_single_one, single_dotProduct, one_mul, Matrix.col_apply,
        stdSympMat_apply]
      split_ifs with hrev
      · have := congrArg Fin.val hrev; simp [Fin.val_rev] at this; omega
      · rfl
    rw [hform0, mul_zero]
  rw [hzero] at hdouble
  linarith

end SymplecticContraction

end Dynamics
