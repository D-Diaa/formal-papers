module

public import PaperLib.RepresentationTheory.Padic.PadicGL.SecondCellLevi

/-!
# Third Second-Cell Odd Parabolic Levi Projection ($M_{3,a}$)

Explicit block-triangular Levi model subgroup $M_{3,a}$ inside
$M_{l,2n+1-l} = \mathrm{GL}_l(F) \times \mathrm{GL}_{2n+1-l}(F)$ ($1 \le l \le n$,
$2a + 1 \le l - 1$) and exact conjugacy identification of the Levi projection
$\mathrm{pr}_M(P_{3,a})$ (`oddOrbitStabP` at $i = 2$), together with an explicit
nontriviality and properness example over `ℚ`.

## Main declarations

* `PadicGL.secondCellLeviModel3`, `PadicGL.secondCellLeviModel3_def`,
  `PadicGL.mem_secondCellLeviModel3_iff`.
* `PadicGL.oddOrbitStabP_two_leviProj_range`.
* `PadicGL.exists_secondCellLeviModel3_nontrivial`.
-/

open Matrix Finset Module

namespace PadicGL

open PaperLib.PadicGL PaperLib.ZelevinskyLanglands

section SecondCellModel3

private lemma antiDiagUnit_mul_self (R : Type*) [CommRing R] (r : ℕ) :
    antiDiagUnit R r * antiDiagUnit R r = 1 :=
  Units.ext (antiDiagMat_mul_self R r)

private lemma embedUpperLeft_eq_imp3 {F : Type*} [Field F] {m : ℕ} {s s' : GL (Fin m) F}
    (h : embedUpperLeft m s = embedUpperLeft m s') : s = s' :=
  Units.ext <| Matrix.ext fun i j ↦ by
    simpa [embedUpperLeft_val, i.2, j.2] using
      congrArg (fun M : GL (Fin (m + 1)) F ↦ M.val i.castSucc j.castSucc) h

private lemma antiDiagConj_mem_mirabolic_iff {F : Type*} [Field F] {r : ℕ} (hr : 0 < r)
    (g : GL (Fin r) F) :
    antiDiagUnit F r * g * antiDiagUnit F r ∈ mirabolicSubgroup F r ↔
      ∀ j : Fin r, g.val ⟨0, hr⟩ j = if j.1 = 0 then 1 else 0 := by
  rw [mem_mirabolicSubgroup_iff]
  have hentry : ∀ i j : Fin r, (antiDiagUnit F r * g * antiDiagUnit F r).val i j =
      g.val i.rev j.rev := fun i j ↦ by
    change (antiDiagMat F r * g.val * antiDiagMat F r) i j = _
    rw [mul_antiDiagMat_apply, antiDiagMat_mul_apply]
  have hrev_last : (⟨r - 1, by omega⟩ : Fin r).rev = ⟨0, hr⟩ := by ext; simp [Fin.val_rev]; omega
  refine ⟨fun hq j ↦ ?_, fun hg _ j ↦ ?_⟩
  · have h0 := hq hr j.rev; rw [hentry, hrev_last, Fin.rev_rev] at h0
    have := j.2; rw [h0]; simp only [Fin.val_rev]; split_ifs <;> first | rfl | omega
  · rw [hentry, hrev_last, hg j.rev]
    have := j.2; simp only [Fin.val_rev]; split_ifs <;> first | rfl | omega

private lemma secondCellLeviSet3_eq_conj (F : Type*) [Field F] {n l a : ℕ}
    (hl : 1 ≤ l) (hln : l ≤ n) (ha : 2 * a + 1 ≤ l - 1) :
    ∃ c : GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F,
      (leviImageSubgroup (by omega : l ≤ 2 * n + 1) (oddOrbitStabP F hl hln 2 a) : Set _) =
        (MulAut.conj c) ''
          {x : GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F |
            ∃ (q : mirabolicSubgroup F (l - 1 - 2 * a)) (sA : antiDiagSymplectic F a)
              (h : antiDiagSymplectic F (n - (l - 1) + a))
              (U : Matrix (Fin (l - 1 - 2 * a)) (Fin (2 * a)) F)
              (Z : Matrix (Fin (l - 1 - 2 * a)) (Fin 1) F)
              (lam : Matrix (Fin (2 * a)) (Fin 1) F)
              (K' : Matrix (Fin (2 * (n - (l - 1) + a))) (Fin (l - 1 - 2 * a - 1)) F),
              (∀ j : Fin (2 * a), (sA.1.valᵀ * antiDiagJ F a * lam) j 0 =
                U ⟨l - 1 - 2 * a - 1, by omega⟩ j) ∧
              x.1.val = secondCell3LeftMat hl (by omega) q.1.val sA.1.val U Z lam ∧
              x.2.val = secondCellRightMat hl hln (by omega) h.1.val
                (antiDiagInvTranspose q.1).val (secondCellRightKMat K')} := by
  let r := l - 1 - 2 * a
  have hk : l - 1 ≤ n := by omega
  have ha0 : 2 * a ≤ l - 1 := by omega
  have hr : 0 < r := by omega
  let revInl : Fin r ⊕ Fin (2 * a) ≃ Fin (2 * a) ⊕ Fin r :=
    (Equiv.sumCongr Fin.revPerm (Equiv.refl _)).trans (Equiv.sumComm _ _)
  let revInr : Fin (2 * (n - (l - 1) + a)) ⊕ Fin r ≃ Fin (2 * (n - (l - 1) + a)) ⊕ Fin r :=
    Equiv.sumCongr (Equiv.refl _) Fin.revPerm
  let c : GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F :=
    (permUnit F (secondCellLeftPerm hl hln ha0 (secondCell2LeftEquiv hl ha0) revInl),
     permUnit F (secondCellRightPerm hl hln ha0 revInr))
  have hle : oddOrbitStabP F hl hln 2 a ≤ twoBlockParabolicFin F l (by omega) := fun _ hp ↦ by
    rw [oddOrbitStabP_def] at hp; exact hp.1
  refine ⟨c, (leviImage_eq_conj_iff (by omega) _ hle c _).mpr ?_⟩
  let e := Equiv.reindexGL (finCongr (by omega : 2 * n + 1 = l + (2 * n + 1 - l))) F
  let w := grassmannRep F n (l - 1) a; let v3 := oddOrbitFiberVec F n l 2 a
  let x3 := w.val.mulVec v3; let ω := swapLastUnit F hl (by omega : l ≤ 2 * n)
  let rLast : Fin r := ⟨r - 1, by omega⟩
  have hrLast_rev : rLast.rev = ⟨0, hr⟩ := by ext; simp [rLast, Fin.val_rev]; omega
  have hv3_eb : v3 = Pi.single (grassmannBlockEquiv hk ha0 (.inr (.inr rLast))) 1 := by
    dsimp only [v3]; rw [oddOrbitFiberVec_two]; simp only [show a < 2 * n by omega, ↓reduceDIte]
    congr 1; ext; simp [grassmannBlockEquiv_inr_inr, rLast, Fin.val_rev]; omega
  have hη_fix_lem : ∀ {g : GL (Fin r) F},
      (antiDiagInvTranspose g).val.mulVec (Pi.single rLast 1) = Pi.single rLast 1 →
      (antiDiagMat F r * (antiDiagInvTranspose g).val).mulVec (Pi.single rLast 1) =
        Pi.single ⟨0, hr⟩ 1 := fun hgfix ↦ by
    rw [← Matrix.mulVec_mulVec, hgfix]; ext i
    rw [Matrix.mulVec_single_one, Matrix.col_apply, antiDiagMat_apply, Pi.single_apply]
    have := i.2; have := Fin.val_rev i; have : rLast.1 = r - 1 := rfl
    simp only [Fin.ext_iff]; split_ifs <;> first | rfl | omega
  have hs_blocks : ∀ {s : GL (Fin (2 * n)) F} {sA : antiDiagSymplectic F a}
      {g : GL (Fin r) F} {h : antiDiagSymplectic F (n - (l - 1) + a)}
      {U : Matrix (Fin r) (Fin (2 * a)) F}
      {X : Matrix (Fin r) (Fin (2 * (n - (l - 1) + a))) F}
      {Z : Matrix (Fin r) (Fin r) F} {V : Matrix (Fin (2 * a)) (Fin r) F}
      {K : Matrix (Fin (2 * (n - (l - 1) + a))) (Fin r) F}
      {K' : Matrix (Fin (2 * (n - (l - 1) + a))) (Fin (r - 1)) F}
      (hK' : ∀ i (j : Fin r), K i j.rev = secondCellRightKMat K' i j)
      (hs : s.val = grassmannStabBlockMat hk ha0 sA.1.val g.val (antiDiagInvTranspose g).val
        h.1.val U X Z V K)
      (p : twoBlockParabolic F l (2 * n + 1 - l))
      (hp : p.1 = e (ω * unipotentLastCol F (x3 - (w * s * w⁻¹).val.mulVec x3) *
        embedUpperLeft (2 * n) (w * s * w⁻¹) * ω⁻¹)),
      let q : GL (Fin r) F := antiDiagUnit F r * g * antiDiagUnit F r
      (c.1⁻¹ * (twoBlockLeviProj F l (2 * n + 1 - l) p).1 * c.1).val =
        secondCell3LeftMat hl ha0 q.val sA.1.val (antiDiagMat F r * U)
          (Matrix.replicateCol (Fin 1) fun i ↦ -Z i.rev rLast)
          (Matrix.replicateCol (Fin 1) fun i ↦ -V i rLast) ∧
      (c.2⁻¹ * (twoBlockLeviProj F l (2 * n + 1 - l) p).2 * c.2).val =
        secondCellRightMat hl hln ha0 h.1.val (antiDiagInvTranspose q).val
          (secondCellRightKMat K') := by
    intro s sA g h U X Z V K K' hK' hs p hp q
    obtain ⟨hpL, hpR⟩ := secondCell_omega_levi_apply hl hln (w * s * w⁻¹)
      (x3 - (w * s * w⁻¹).val.mulVec x3) p hp
    have hsub := grassmannStabBlockMat_submatrix hk ha0 sA.1.val g.val
      (antiDiagInvTranspose g).val h.1.val U X Z V K
    have hq_val : ∀ ri rj : Fin r, q.val ri rj = g.val ri.rev rj.rev := fun ri rj ↦ by
      change (antiDiagMat F r * g.val * antiDiagMat F r) ri rj = _
      rw [mul_antiDiagMat_apply, antiDiagMat_mul_apply]
    have hq_sharp : ∀ ri rj : Fin r, (antiDiagInvTranspose q).val ri rj =
        (antiDiagInvTranspose g).val ri.rev rj.rev := fun ri rj ↦ by
      have hq_inv : q.inv = antiDiagMat F r * g.inv * antiDiagMat F r := by
        change (antiDiagUnit F r * g * antiDiagUnit F r)⁻¹.val = _
        rw [_root_.mul_inv_rev, _root_.mul_inv_rev, antiDiagUnit_inv]
        simp only [Units.val_mul, coe_antiDiagUnit, Matrix.mul_assoc]; rfl
      rw [antiDiagInvTranspose_apply, antiDiagInvTranspose_apply, Fin.rev_rev, Fin.rev_rev]
      change q.inv rj.rev ri.rev = g.inv rj ri
      rw [hq_inv, mul_antiDiagMat_apply, antiDiagMat_mul_apply, Fin.rev_rev, Fin.rev_rev]
    refine ⟨secondCellLeftConj_apply hl hln ha0 (secondCell2LeftEquiv hl ha0) revInl s
        (x3 - (w * s * w⁻¹).val.mulVec x3) p hpL
        (Matrix.fromBlocks q.val (antiDiagMat F r * U) 0 sA.1.val) _
        (fun xi xj ↦ ?_) (fun xi ↦ ?_),
      secondCellRightConj_apply hl hln ha0 revInr s p hpR _ fun xi xj ↦ ?_⟩
    · rw [hs]; have h0 := congrArg (fun M ↦ M (.inl (revInl xi)) (.inl (revInl xj))) hsub
      rcases xi with ri | ai <;> rcases xj with rj | aj <;>
        simpa [Matrix.submatrix_apply, revInl, hq_val, antiDiagMat_mul_apply] using h0
    · rw [grassmannRep_fiber_shear_apply s v3, Pi.sub_apply, hv3_eb, Matrix.mulVec_single_one,
        Matrix.col_apply, Pi.single_eq_of_ne (fun h0 ↦ by
          have := (grassmannBlockEquiv hk ha0).injective h0; simp at this), hs]
      have h0 := congrArg (fun M ↦ M (.inl (revInl xi)) (.inr (.inr rLast))) hsub
      rw [Matrix.submatrix_apply] at h0; rw [h0]
      rcases xi with ri | ai <;> simp [revInl]
    · rw [hs]; have h0 := congrArg (fun M ↦ M (.inr (revInr xi)) (.inr (revInr xj))) hsub
      rw [Matrix.submatrix_apply] at h0; rw [h0]
      rcases xi with mi | ri <;> rcases xj with mj | rj
      · simp [revInr]
      · simp [revInr, hK' mi rj]
      · simp [revInr]
      · simp only [revInr, Equiv.sumCongr_apply, Fin.revPerm_apply, Sum.map_inr,
          Matrix.fromBlocks_apply₂₂]; exact (hq_sharp ri rj).symm
  constructor
  · intro p0 hp0 p hp
    obtain ⟨s, hsH, hp0_eq⟩ := (mem_oddOrbitStabP_iff hl hln 2 a p0).mp hp0
    obtain ⟨s', hsS', -, hsEq⟩ := (mem_oddOrbitStabH_iff hl hln 2 a _).mp hsH
    cases embedUpperLeft_eq_imp3 hsEq.symm
    obtain ⟨sA, g, h, U, X, Z, _, hs_mat⟩ := (grassmannStabilizer_block_iff hk ha0 s).mp hsS'
    let K := h.1.val * antiDiagJ F (n - (l - 1) + a) * Xᵀ * antiDiagMat F r *
      (antiDiagInvTranspose g).val
    let V := sA.1.val * antiDiagJ F a * Uᵀ * antiDiagMat F r * (antiDiagInvTranspose g).val
    obtain ⟨hH_iff, hcond_iff⟩ := mem_oddOrbitStabH_two_block_iff hl hln ha hsS' hs_mat
    obtain ⟨hgfix, hK0⟩ := hH_iff.mp hsH
    let q : mirabolicSubgroup F r := ⟨antiDiagUnit F r * g * antiDiagUnit F r,
      (antiDiagConj_mem_mirabolic_iff hr g).mpr (hcond_iff.mp ⟨hgfix, hK0⟩).1⟩
    let K' : Matrix (Fin (2 * (n - (l - 1) + a))) (Fin (r - 1)) F :=
      Matrix.of fun i j ↦ K i (⟨j.1 + 1, by omega⟩ : Fin r).rev
    have hK' : ∀ i (j : Fin r), K i j.rev = secondCellRightKMat K' i j := fun i j ↦ by
      rw [secondCellRightKMat_apply]; dsimp only [K', Matrix.of_apply]
      by_cases hj : j.1 = 0
      · simp only [hj, ↓reduceDIte, show j.rev = rLast by ext; simp [rLast, Fin.val_rev, hj]]
        have h0 := congrFun hK0 i
        rwa [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] at h0
      · simp only [hj, ↓reduceDIte]; congr 2; ext; dsimp; omega
    let U' : Matrix (Fin r) (Fin (2 * a)) F := antiDiagMat F r * U
    let lam : Matrix (Fin (2 * a)) (Fin 1) F := Matrix.of fun i _ ↦ -V i rLast
    have hlink : ∀ j : Fin (2 * a),
        (sA.1.valᵀ * antiDiagJ F a * lam) j 0 = U' rLast j := fun j ↦ by
      have hlam_vec : (fun i ↦ lam i 0) =
          -((sA.1.val * antiDiagJ F a * Uᵀ).mulVec (Pi.single ⟨0, hr⟩ 1)) := by
        ext i; dsimp only [lam, Matrix.of_apply, Pi.neg_apply, V]
        rw [← hη_fix_lem hgfix, Matrix.mulVec_mulVec, show sA.1.val * antiDiagJ F a * Uᵀ *
            (antiDiagMat F r * (antiDiagInvTranspose g).val) =
            sA.1.val * antiDiagJ F a * Uᵀ * antiDiagMat F r * (antiDiagInvTranspose g).val by
              simp only [Matrix.mul_assoc], Matrix.mulVec_single_one, Matrix.col_apply]
      rw [show (sA.1.valᵀ * antiDiagJ F a * lam) j 0 =
          ((sA.1.valᵀ * antiDiagJ F a).mulVec fun i ↦ lam i 0) j by
            simp [Matrix.mul_apply, Matrix.mulVec, dotProduct],
        hlam_vec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
        show (sA.1.valᵀ * antiDiagJ F a) * (sA.1.val * antiDiagJ F a * Uᵀ) = -Uᵀ by
          calc _ = ((sA.1.valᵀ * antiDiagJ F a * sA.1.val) * antiDiagJ F a) * Uᵀ := by
                    simp only [Matrix.mul_assoc]
            _ = -Uᵀ := by rw [sA.2, antiDiagJ_mul_self, Matrix.neg_mul, Matrix.one_mul],
        Matrix.neg_mulVec, neg_neg, Matrix.mulVec_single_one, Matrix.col_apply,
        Matrix.transpose_apply]
      dsimp only [U']; rw [antiDiagMat_mul_apply, hrLast_rev]
    obtain ⟨hL, hR⟩ := hs_blocks hK' hs_mat p (hp.trans (congrArg e hp0_eq))
    exact ⟨q, sA, h, U', _, lam, K', hlink, hL, hR⟩
  · rintro m ⟨q, sA, h, U', Zcol, lam, K', hlink, hm1, hm2⟩
    let g : GL (Fin r) F := antiDiagUnit F r * q.1 * antiDiagUnit F r
    have hq_eq : antiDiagUnit F r * g * antiDiagUnit F r = q.1 := by
      dsimp only [g]
      calc _ = (antiDiagUnit F r * antiDiagUnit F r) * q.1 *
                (antiDiagUnit F r * antiDiagUnit F r) := by group
        _ = q.1 := by rw [antiDiagUnit_mul_self, one_mul, mul_one]
    have hg_row : ∀ j : Fin r, g.val ⟨0, hr⟩ j = if j.1 = 0 then 1 else 0 :=
      (antiDiagConj_mem_mirabolic_iff hr g).mp (hq_eq ▸ q.2)
    let U : Matrix (Fin r) (Fin (2 * a)) F := antiDiagMat F r * U'
    have hU' : antiDiagMat F r * U = U' := by
      dsimp only [U]; rw [← Matrix.mul_assoc, antiDiagMat_mul_self, Matrix.one_mul]
    let K : Matrix (Fin (2 * (n - (l - 1) + a))) (Fin r) F :=
      secondCellRightKMat K' * antiDiagMat F r
    have hK' : ∀ i (j : Fin r), K i j.rev = secondCellRightKMat K' i j := fun i j ↦ by
      dsimp only [K]; rw [mul_antiDiagMat_apply, Fin.rev_rev]
    have hK_last : K.mulVec (Pi.single rLast 1) = 0 := funext fun i ↦ by
      rw [Matrix.mulVec_single_one, Matrix.col_apply,
        show rLast = (⟨0, hr⟩ : Fin r).rev by ext; simp [rLast, Fin.val_rev],
        hK' i ⟨0, hr⟩, secondCellRightKMat_apply]; simp
    let wLast : Fin r → F := -(q.1.inv.mulVec fun i ↦ Zcol i 0)
    obtain ⟨Z, s, hsS, hK_eq, hs_mat, hZ_col⟩ :=
      exists_grassmannStabilizer_lift hk ha0 sA g h U K wLast
    let X := g.val * antiDiagMat F r * Kᵀ * antiDiagJ F (n - (l - 1) + a) * h.1.val
    let V := sA.1.val * antiDiagJ F a * Uᵀ * antiDiagMat F r * (antiDiagInvTranspose g).val
    have hX_row : ∀ j : Fin (2 * (n - (l - 1) + a)), X ⟨0, hr⟩ j = 0 := fun j ↦ by
      have hK_col0 : ∀ b, K b rLast = 0 := fun b ↦ by
        simpa [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun hK_last b
      have hgKT : ∀ b, (g.val * antiDiagMat F r * Kᵀ) ⟨0, hr⟩ b = 0 := fun b ↦ by
        rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun c _ ↦ ?_
        rw [mul_antiDiagMat_apply, hg_row c.rev, Matrix.transpose_apply]
        by_cases hc : c.rev.1 = 0
        · have hcL : c = rLast := by
            have := c.2; have := Fin.val_rev c; ext; dsimp [rLast]; omega
          simp only [hcL, hK_col0 b, mul_zero]
        · simp only [hc, ↓reduceIte, zero_mul]
      rw [show X = (g.val * antiDiagMat F r * Kᵀ) * (antiDiagJ F (n - (l - 1) + a) * h.1.val) by
          dsimp only [X]; simp only [Matrix.mul_assoc], Matrix.mul_apply]
      exact Finset.sum_eq_zero fun b _ ↦ by rw [hgKT b, zero_mul]
    have hs_mat' : s.val = grassmannStabBlockMat hk ha0 sA.1.val g.val
        (antiDiagInvTranspose g).val h.1.val U X Z V
        (h.1.val * antiDiagJ F (n - (l - 1) + a) * Xᵀ * antiDiagMat F r *
          (antiDiagInvTranspose g).val) := by
      rw [← hK_eq]; exact hs_mat
    obtain ⟨hH_iff, hcond_iff⟩ := mem_oddOrbitStabH_two_block_iff hl hln ha hsS hs_mat'
    obtain ⟨hgfix, _⟩ := hcond_iff.mpr ⟨hg_row, hX_row⟩
    have hsH : embedUpperLeft (2 * n) s ∈ oddOrbitStabH F hl hln 2 a :=
      hH_iff.mpr ⟨hgfix, hK_eq ▸ hK_last⟩
    have hZcol_eq : Matrix.replicateCol (Fin 1) (fun i ↦ -Z i.rev rLast) = Zcol := by
      ext i p; cases Subsingleton.elim p 0; rw [Matrix.replicateCol_apply]
      have hz_i := congrFun (hZ_col hr) i.rev
      rw [Matrix.mulVec_single_one, Matrix.col_apply] at hz_i; rw [hz_i]
      have h1 : g.val * antiDiagMat F r = antiDiagMat F r * q.1.val := by
        rw [← hq_eq]; simp only [Units.val_mul, coe_antiDiagUnit, ← Matrix.mul_assoc,
          antiDiagMat_mul_self, Matrix.one_mul]
      rw [h1, ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Finset.sum_eq_single i
        (fun k _ hki ↦ by
          rw [antiDiagMat_apply, Fin.rev_rev]; simp [show i ≠ k from fun h0 ↦ hki h0.symm])
        (fun h0 ↦ absurd (Finset.mem_univ _) h0), antiDiagMat_apply, Fin.rev_rev]
      dsimp only [wLast]
      simp [Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    have hlam_eq : Matrix.replicateCol (Fin 1) (fun i ↦ -V i rLast) = lam := by
      have hV_col : Matrix.replicateCol (Fin 1) (fun i ↦ -V i rLast) =
          -(sA.1.val * antiDiagJ F a * Uᵀ *
            Matrix.replicateCol (Fin 1) fun i ↦ if i.1 = 0 then (1 : F) else 0) := by
        ext i p; cases Subsingleton.elim p 0
        have hv : V i rLast = ((sA.1.val * antiDiagJ F a * Uᵀ).mulVec
            ((antiDiagMat F r * (antiDiagInvTranspose g).val).mulVec (Pi.single rLast 1))) i := by
          dsimp only [V]
          rw [Matrix.mulVec_mulVec, show sA.1.val * antiDiagJ F a * Uᵀ *
              (antiDiagMat F r * (antiDiagInvTranspose g).val) =
              sA.1.val * antiDiagJ F a * Uᵀ * antiDiagMat F r * (antiDiagInvTranspose g).val by
                simp only [Matrix.mul_assoc], Matrix.mulVec_single_one, Matrix.col_apply]
        rw [Matrix.replicateCol_apply, hv, hη_fix_lem hgfix, Matrix.neg_apply]; congr 1
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply, Fin.ext_iff]
      have hlink_mat : sA.1.valᵀ * antiDiagJ F a * lam =
          Uᵀ * Matrix.replicateCol (Fin 1) fun i ↦ if i.1 = 0 then (1 : F) else 0 := by
        ext j p; cases Subsingleton.elim p 0
        rw [hlink j, Matrix.mul_apply, Finset.sum_eq_single ⟨0, hr⟩
          (fun c _ hc ↦ by simp [show c.1 ≠ 0 from fun h0 ↦ hc (Fin.ext h0)])
          (fun h0 ↦ absurd (Finset.mem_univ _) h0)]
        simp only [Matrix.transpose_apply, Matrix.replicateCol_apply, ↓reduceIte, mul_one]
        rw [← hU', antiDiagMat_mul_apply, hrLast_rev]
      have hsA_L : (-antiDiagJ F a * sA.1.valᵀ * antiDiagJ F a) * sA.1.val = 1 := by
        calc _ = -antiDiagJ F a * (sA.1.valᵀ * antiDiagJ F a * sA.1.val) := by
                simp only [Matrix.mul_assoc]
          _ = 1 := by rw [sA.2, Matrix.neg_mul, antiDiagJ_mul_self, neg_neg]
      have hsA_R : sA.1.val * antiDiagJ F a * sA.1.valᵀ * (-antiDiagJ F a) = 1 := by
        calc _ = sA.1.val * (-antiDiagJ F a * sA.1.valᵀ * antiDiagJ F a) := by
                simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
          _ = 1 := mul_eq_one_comm.mp hsA_L
      calc Matrix.replicateCol (Fin 1) (fun i ↦ -V i rLast)
            = -(sA.1.val * antiDiagJ F a * (sA.1.valᵀ * antiDiagJ F a * lam)) := by
                rw [hV_col, Matrix.mul_assoc, hlink_mat]
        _ = -((sA.1.val * antiDiagJ F a * sA.1.valᵀ * (-antiDiagJ F a)) * (-lam)) := by
              simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
        _ = lam := by rw [hsA_R, Matrix.one_mul, neg_neg]
    let p0 := ω * unipotentLastCol F (x3 - (w * s * w⁻¹).val.mulVec x3) *
      embedUpperLeft (2 * n) (w * s * w⁻¹) * ω⁻¹
    refine ⟨p0, (mem_oddOrbitStabP_iff hl hln 2 a p0).mpr ⟨s, hsH, rfl⟩, fun p hp ↦ ?_⟩
    obtain ⟨hL, hR⟩ := hs_blocks hK' hs_mat p hp
    rw [hq_eq, hU', hZcol_eq, hlam_eq] at hL; rw [hq_eq] at hR
    exact ⟨hL.trans hm1.symm, hR.trans hm2.symm⟩

/-- Second-cell Levi model subgroup $M_{3,a}$ inside
$\mathrm{GL}_l(F) \times \mathrm{GL}_{2n+1-l}(F)$ ($1 \le l \le n$, $2a + 1 \le l - 1$). -/
@[expose] public def secondCellLeviModel3 (F : Type*) [Field F] {n l a : ℕ}
    (hl : 1 ≤ l) (hln : l ≤ n) (ha : 2 * a + 1 ≤ l - 1) :
    Subgroup (GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F) where
  carrier := {x | ∃ (q : mirabolicSubgroup F (l - 1 - 2 * a)) (sA : antiDiagSymplectic F a)
    (h : antiDiagSymplectic F (n - (l - 1) + a))
    (U : Matrix (Fin (l - 1 - 2 * a)) (Fin (2 * a)) F)
    (Z : Matrix (Fin (l - 1 - 2 * a)) (Fin 1) F)
    (lam : Matrix (Fin (2 * a)) (Fin 1) F)
    (K' : Matrix (Fin (2 * (n - (l - 1) + a))) (Fin (l - 1 - 2 * a - 1)) F),
    (∀ j : Fin (2 * a), (sA.1.valᵀ * antiDiagJ F a * lam) j 0 =
      U ⟨l - 1 - 2 * a - 1, by omega⟩ j) ∧
    x.1.val = secondCell3LeftMat hl (by omega) q.1.val sA.1.val U Z lam ∧
    x.2.val = secondCellRightMat hl hln (by omega) h.1.val
      (antiDiagInvTranspose q.1).val (secondCellRightKMat K')}
  one_mem' := by obtain ⟨c, hc⟩ := secondCellLeviSet3_eq_conj F hl hln ha
                 exact (subgroup_closure_of_conj_eq _ c _ hc).1
  mul_mem' := by obtain ⟨c, hc⟩ := secondCellLeviSet3_eq_conj F hl hln ha
                 exact (subgroup_closure_of_conj_eq _ c _ hc).2.1
  inv_mem' := by obtain ⟨c, hc⟩ := secondCellLeviSet3_eq_conj F hl hln ha
                 exact (subgroup_closure_of_conj_eq _ c _ hc).2.2

/-- Underlying carrier set of `PadicGL.secondCellLeviModel3`. -/
public lemma secondCellLeviModel3_def (F : Type*) [Field F] {n l a : ℕ}
    (hl : 1 ≤ l) (hln : l ≤ n) (ha : 2 * a + 1 ≤ l - 1) :
    (secondCellLeviModel3 F hl hln ha : Set (GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F)) =
      {x | ∃ (q : mirabolicSubgroup F (l - 1 - 2 * a)) (sA : antiDiagSymplectic F a)
        (h : antiDiagSymplectic F (n - (l - 1) + a))
        (U : Matrix (Fin (l - 1 - 2 * a)) (Fin (2 * a)) F)
        (Z : Matrix (Fin (l - 1 - 2 * a)) (Fin 1) F)
        (lam : Matrix (Fin (2 * a)) (Fin 1) F)
        (K' : Matrix (Fin (2 * (n - (l - 1) + a))) (Fin (l - 1 - 2 * a - 1)) F),
        (∀ j : Fin (2 * a), (sA.1.valᵀ * antiDiagJ F a * lam) j 0 =
          U ⟨l - 1 - 2 * a - 1, by omega⟩ j) ∧
        x.1.val = secondCell3LeftMat hl (by omega) q.1.val sA.1.val U Z lam ∧
        x.2.val = secondCellRightMat hl hln (by omega) h.1.val
          (antiDiagInvTranspose q.1).val (secondCellRightKMat K')} := rfl

/-- Membership characterization for `PadicGL.secondCellLeviModel3`. -/
public lemma mem_secondCellLeviModel3_iff {F : Type*} [Field F] {n l a : ℕ}
    (hl : 1 ≤ l) (hln : l ≤ n) (ha : 2 * a + 1 ≤ l - 1)
    {x : GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F} :
    x ∈ secondCellLeviModel3 F hl hln ha ↔
      ∃ (q : mirabolicSubgroup F (l - 1 - 2 * a)) (sA : antiDiagSymplectic F a)
        (h : antiDiagSymplectic F (n - (l - 1) + a))
        (U : Matrix (Fin (l - 1 - 2 * a)) (Fin (2 * a)) F)
        (Z : Matrix (Fin (l - 1 - 2 * a)) (Fin 1) F)
        (lam : Matrix (Fin (2 * a)) (Fin 1) F)
        (K' : Matrix (Fin (2 * (n - (l - 1) + a))) (Fin (l - 1 - 2 * a - 1)) F),
        (∀ j : Fin (2 * a), (sA.1.valᵀ * antiDiagJ F a * lam) j 0 =
          U ⟨l - 1 - 2 * a - 1, by omega⟩ j) ∧
        x.1.val = secondCell3LeftMat hl (by omega) q.1.val sA.1.val U Z lam ∧
        x.2.val = secondCellRightMat hl hln (by omega) h.1.val
          (antiDiagInvTranspose q.1).val (secondCellRightKMat K') := Iff.rfl

/-- Second-cell Levi projection conjugacy for $P_{3,a}$: for $1 \le l \le n$ and
$2a + 1 \le l - 1$, $\mathrm{pr}_M(P_{3,a})$ is conjugate in $\mathrm{GL}_l(F) \times
\mathrm{GL}_{2n+1-l}(F)$ to `secondCellLeviModel3 F hl hln ha`. -/
public theorem oddOrbitStabP_two_leviProj_range (F : Type*) [Field F] {n l a : ℕ}
    (hl : 1 ≤ l) (hln : l ≤ n) (ha : 2 * a + 1 ≤ l - 1) :
    let e : GL (Fin (2 * n + 1)) F ≃* GL (Fin (l + (2 * n + 1 - l))) F :=
      Equiv.reindexGL (finCongr (by omega : 2 * n + 1 = l + (2 * n + 1 - l))) F
    ∃ c : GL (Fin l) F × GL (Fin (2 * n + 1 - l)) F,
      (twoBlockLeviProj F l (2 * n + 1 - l)) ''
          {p : twoBlockParabolic F l (2 * n + 1 - l) |
            p.1 ∈ (oddOrbitStabP F hl hln 2 a).map e.toMonoidHom} =
        ((secondCellLeviModel3 F hl hln ha).map (MulAut.conj c).toMonoidHom : Set _) :=
  secondCellLeviSet3_eq_conj F hl hln ha

/-- Over `ℚ` at $(n, l, a) = (2, 2, 0)$, the subgroup `secondCellLeviModel3` inside
$\mathrm{GL}_2(\mathbb{Q}) \times \mathrm{GL}_3(\mathbb{Q})$ is nontrivial and proper. -/
public theorem exists_secondCellLeviModel3_nontrivial :
    let hln : 2 ≤ 2 := le_rfl
    let hl : 1 ≤ 2 := by decide
    let ha3 : 2 * 0 + 1 ≤ 2 - 1 := by decide
    (∃ x ∈ secondCellLeviModel3 ℚ hl hln ha3, x ≠ 1) ∧
    (∃ y : GL (Fin 2) ℚ × GL (Fin 3) ℚ, y ∉ secondCellLeviModel3 ℚ hl hln ha3) := by
  intro hln hl ha3
  let u2 : GL (Fin 2) ℚ := unipotentLastCol ℚ (fun _ : Fin 1 ↦ (1 : ℚ))
  have hu2_ne : u2.val 0 1 ≠ 0 := by simp [u2, unipotentLastCol_apply]
  let bad2 : GL (Fin 2) ℚ := permUnit ℚ (Equiv.swap (0 : Fin 2) 1)
  let ha0 : 2 * 0 ≤ 2 - 1 := by decide
  have he2_0 : ∀ h0 : 2 * 0 ≤ 2 - 1, (secondCell2LeftEquiv hl h0).symm 0 = .inl (.inl 0) :=
    fun _ ↦ (by decide : (secondCell2LeftEquiv hl ha0).symm 0 = .inl (.inl 0))
  have he2_1 : ∀ h0 : 2 * 0 ≤ 2 - 1, (secondCell2LeftEquiv hl h0).symm 1 = .inr 0 :=
    fun _ ↦ (by decide : (secondCell2LeftEquiv hl ha0).symm 1 = .inr 0)
  refine ⟨⟨(u2, 1), (mem_secondCellLeviModel3_iff hl hln ha3).mpr
      ⟨1, 1, 1, 0, Matrix.of (fun _ _ ↦ 1), 0, 0, fun j ↦ Fin.elim0 j, ?_, ?_⟩,
      fun hEq ↦ hu2_ne (congrArg (fun p : GL (Fin 2) ℚ × GL (Fin 3) ℚ ↦ p.1.val 0 1) hEq)⟩,
    ⟨(bad2, 1), fun hmem ↦ ?_⟩⟩
  · ext i j; rw [secondCell3LeftMat_def]
    fin_cases i <;> fin_cases j <;>
      simp [u2, unipotentLastCol_apply, Matrix.submatrix_apply, he2_0, he2_1]
  · have hK0 : secondCellRightKMat (r := 1) (0 : Matrix (Fin 2) (Fin 0) ℚ) = 0 := by
      ext a b; simp [secondCellRightKMat_apply, Subsingleton.elim b 0]
    rw [hK0, secondCellRightMat_def]
    simp [Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
  · obtain ⟨_, _, _, _, _, _, _, _, hL, -⟩ := (mem_secondCellLeviModel3_iff hl hln ha3).mp hmem
    rw [secondCell3LeftMat_def] at hL
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 1 0) hL
    simp [bad2, permUnit_apply, Matrix.submatrix_apply, he2_0, he2_1] at h0

end SecondCellModel3

end PadicGL
