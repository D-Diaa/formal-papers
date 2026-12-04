module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.SymplecticFundamental

/-!
# Irreducibility of Fundamental Symplectic Representations

This module proves that each fundamental representation `wedgeFund g k` (`1 ≤ k ≤ g`) of
`Sp(2g, ℝ)` is irreducible (`Dynamics.wedgeFund_irreducible`) via weight-space projection from the
diagonal symplectic torus, symplectic rotation reflections, symplectic contraction vanishing, and
transvection weight raising.
-/

@[expose] public section

open scoped Matrix InnerProductSpace BigOperators
open Matrix Module

namespace Dynamics

/-! ### 1. Symplectic Weights and Diagonal Torus Projectors -/

section Irreducibility

/-- Symplectic weight of `I : WedgeIdx g k` at coordinate `p : Fin g`, taking values in
`{-1, 0, 1}`. -/
def idxWeight {g k : ℕ} (I : WedgeIdx g k) (p : Fin g) : ℤ :=
  (if (⟨p.1, by omega⟩ : Fin (2 * g)) ∈ I.1 then (1 : ℤ) else 0) -
  (if (⟨p.1, by omega⟩ : Fin (2 * g)).rev ∈ I.1 then (1 : ℤ) else 0)

lemma idxWeight_def {g k : ℕ} (I : WedgeIdx g k) (p : Fin g) :
    idxWeight I p =
      (if (⟨p.1, by omega⟩ : Fin (2 * g)) ∈ I.1 then (1 : ℤ) else 0) -
      (if (⟨p.1, by omega⟩ : Fin (2 * g)).rev ∈ I.1 then (1 : ℤ) else 0) := rfl

lemma idxWeight_cases {g k : ℕ} (I : WedgeIdx g k) (p : Fin g) :
    idxWeight I p = 1 ∨ idxWeight I p = 0 ∨ idxWeight I p = -1 := by
  rw [idxWeight_def]; split_ifs <;> omega

/-- Diagonal symplectic torus element scaling `e_p` by `2` and `e_{rev p}` by `1/2`. -/
noncomputable def diagCoordMat (g : ℕ) (p : Fin g) : Matrix (Fin (2 * g)) (Fin (2 * g)) ℝ :=
  Matrix.diagonal fun i : Fin (2 * g) ↦
    if i = ⟨p.1, by omega⟩ then (2 : ℝ)
    else if i = (⟨p.1, by omega⟩ : Fin (2 * g)).rev then (1 / 2 : ℝ)
    else 1

@[simp] lemma diagCoordMat_transpose (g : ℕ) (p : Fin g) :
    (diagCoordMat g p)ᵀ = diagCoordMat g p :=
  Matrix.diagonal_transpose _

lemma isSympMat_diagCoordMat (g : ℕ) (p : Fin g) : IsSympMat g (diagCoordMat g p) := by
  let ip : Fin (2 * g) := ⟨p.1, by omega⟩
  have hne : ip ≠ ip.rev := by
    intro h; have := congrArg Fin.val h; simp [ip, Fin.val_rev] at this; omega
  refine isSympMat_diagonal_reciprocal fun i ↦ ?_
  change (if i = ip then (2 : ℝ) else if i = ip.rev then (1 / 2 : ℝ) else 1) *
    (if i.rev = ip then (2 : ℝ) else if i.rev = ip.rev then (1 / 2 : ℝ) else 1) = 1
  by_cases h1 : i = ip
  · subst h1; simp [hne.symm]
  · by_cases h2 : i = ip.rev
    · subst h2; simp [hne.symm, Fin.rev_rev]
    · have hr1 : i.rev ≠ ip := fun h ↦ h2 (by rw [← h, Fin.rev_rev])
      have hr2 : i.rev ≠ ip.rev := fun h ↦ h1 (by rw [← Fin.rev_rev i, h, Fin.rev_rev])
      simp [h1, h2, hr1, hr2]

private lemma wedgeOp_diagCoordMat_coord {g k : ℕ} (p : Fin g) (u : WedgeSpace g k)
    (I : WedgeIdx g k) :
    (wedgeOp g k (diagCoordMat g p) u) I =
      (if idxWeight I p = 1 then (2 : ℝ) else if idxWeight I p = 0 then 1 else 1 / 2) * u I := by
  let ip : Fin (2 * g) := ⟨p.1, by omega⟩
  have hne : ip ≠ ip.rev := by
    intro h; have := congrArg Fin.val h; simp [ip, Fin.val_rev] at this; omega
  rw [wedgeOp_apply_coord, diagCoordMat, wedgeMat_diagonal, Finset.sum_eq_single I]
  · simp only [Matrix.diagonal_apply, ↓reduceIte]
    congr 1
    let f : Fin (2 * g) → ℝ := fun i ↦
      if i = ip then (2 : ℝ) else if i = ip.rev then (1 / 2 : ℝ) else 1
    have hprod_eq : ∏ i ∈ I.1, f i =
        (if ip ∈ I.1 then (2 : ℝ) else 1) * (if ip.rev ∈ I.1 then (1 / 2 : ℝ) else 1) := by
      rw [← Finset.prod_filter_ne_one]
      have hsplit : ∏ i ∈ I.1.filter (fun i ↦ f i ≠ 1), f i =
          ∏ i ∈ ({ip, ip.rev} : Finset (Fin (2 * g))), if i ∈ I.1 then f i else 1 := by
        rw [← Finset.prod_filter]
        refine Finset.prod_congr ?_ fun _ _ ↦ rfl
        ext i
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hiI, hne1⟩
          refine ⟨?_, hiI⟩
          by_contra h; push Not at h; exact hne1 (by simp [f, h.1, h.2])
        · rintro ⟨(rfl | rfl), hiI⟩
          · exact ⟨hiI, by simp [f]⟩
          · exact ⟨hiI, by simp [f, hne.symm]⟩
      rw [hsplit, Finset.prod_pair hne]
      simp [f, hne.symm]
    change ∏ i ∈ I.1, f i = _
    rw [hprod_eq, idxWeight_def]
    by_cases h1 : ip ∈ I.1 <;> by_cases h2 : ip.rev ∈ I.1 <;>
      simp [ip, h1, h2]
  · intro J _ hJI; simp [hJI.symm]
  · intro h; exact (h (Finset.mem_univ I)).elim

/-- Three-point Lagrange projector onto the `val`-eigenspace (`val ∈ {-1, 0, 1}`) of coordinate
`p` in the diagonal symplectic torus. -/
noncomputable def coordWeightProj (g k : ℕ) (p : Fin g) (val : ℤ) :
    WedgeSpace g k →ₗ[ℝ] WedgeSpace g k :=
  let T := wedgeOp g k (diagCoordMat g p)
  if val = 1 then
    (2 / 3 : ℝ) • (T ∘ₗ T - (3 / 2 : ℝ) • T + (1 / 2 : ℝ) • LinearMap.id)
  else if val = 0 then
    (-2 : ℝ) • (T ∘ₗ T - (5 / 2 : ℝ) • T + LinearMap.id)
  else
    (4 / 3 : ℝ) • (T ∘ₗ T - (3 : ℝ) • T + (2 : ℝ) • LinearMap.id)

private lemma coordWeightProj_mem {g k : ℕ} {U : Submodule ℝ (WedgeSpace g k)}
    (hU_inv : ∀ A, IsSympMat g A → ∀ u ∈ U, wedgeOp g k A u ∈ U)
    (p : Fin g) (val : ℤ) {u : WedgeSpace g k} (hu : u ∈ U) :
    coordWeightProj g k p val u ∈ U := by
  have hT : ∀ v ∈ U, wedgeOp g k (diagCoordMat g p) v ∈ U :=
    hU_inv _ (isSympMat_diagCoordMat g p)
  have h1 := hT u hu
  have h2 := hT _ h1
  unfold coordWeightProj
  split_ifs
  · exact U.smul_mem _ (U.add_mem (U.sub_mem h2 (U.smul_mem _ h1)) (U.smul_mem _ hu))
  · exact U.smul_mem _ (U.add_mem (U.sub_mem h2 (U.smul_mem _ h1)) hu)
  · exact U.smul_mem _ (U.add_mem (U.sub_mem h2 (U.smul_mem _ h1)) (U.smul_mem _ hu))

private lemma coordWeightProj_coord {g k : ℕ} (p : Fin g) {val : ℤ}
    (hval : val = 1 ∨ val = 0 ∨ val = -1) (u : WedgeSpace g k) (I : WedgeIdx g k) :
    (coordWeightProj g k p val u) I = if idxWeight I p = val then u I else 0 := by
  unfold coordWeightProj
  dsimp only
  have h01 : (0 : ℤ) ≠ 1 := by decide
  have hm11 : (-1 : ℤ) ≠ 1 := by decide
  have hm10 : (-1 : ℤ) ≠ 0 := by decide
  rcases hval with rfl | rfl | rfl
  · simp only [↓reduceIte, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.id_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply,
      smul_eq_mul, wedgeOp_diagCoordMat_coord]
    rcases idxWeight_cases I p with h | h | h <;> rw [h] <;> norm_num <;> ring
  · simp only [h01, ↓reduceIte, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.id_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply,
      smul_eq_mul, wedgeOp_diagCoordMat_coord]
    rcases idxWeight_cases I p with h | h | h <;> rw [h] <;> norm_num <;> ring
  · simp only [hm11, hm10, ↓reduceIte, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, PiLp.smul_apply,
      PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, wedgeOp_diagCoordMat_coord]
    rcases idxWeight_cases I p with h | h | h <;> rw [h] <;> norm_num <;> ring

/-- Full weight-space projector onto weight `w : Fin g → ℤ` (for `w p ∈ {-1, 0, 1}`). -/
noncomputable def weightProj (g k : ℕ) (w : Fin g → ℤ) :
    WedgeSpace g k →ₗ[ℝ] WedgeSpace g k :=
  (List.finRange g).foldl (fun acc p ↦ coordWeightProj g k p (w p) ∘ₗ acc) LinearMap.id

@[simp] lemma weightProj_coord {g k : ℕ} {w : Fin g → ℤ}
    (hw : ∀ p, w p = 1 ∨ w p = 0 ∨ w p = -1) (u : WedgeSpace g k) (I : WedgeIdx g k) :
    (weightProj g k w u) I = if idxWeight I = w then u I else 0 := by
  have hfold : ∀ (l : List (Fin g)) (acc : WedgeSpace g k →ₗ[ℝ] WedgeSpace g k),
      ((l.foldl (fun a p ↦ coordWeightProj g k p (w p) ∘ₗ a) acc) u) I =
        if ∀ p ∈ l, idxWeight I p = w p then (acc u) I else 0 := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons p ps ih =>
      intro acc
      simp only [List.foldl_cons, ih, LinearMap.comp_apply, coordWeightProj_coord p (hw p)]
      by_cases h1 : ∀ q ∈ ps, idxWeight I q = w q <;> by_cases h2 : idxWeight I p = w p <;>
        simp [h1, h2]
  rw [weightProj, hfold]
  have hiff : (∀ p ∈ List.finRange g, idxWeight I p = w p) ↔ idxWeight I = w := by
    simp [funext_iff]
  simp only [hiff, LinearMap.id_apply]

private lemma weightProj_mem {g k : ℕ} {U : Submodule ℝ (WedgeSpace g k)}
    (hU_inv : ∀ A, IsSympMat g A → ∀ u ∈ U, wedgeOp g k A u ∈ U)
    (w : Fin g → ℤ) {u : WedgeSpace g k} (hu : u ∈ U) :
    weightProj g k w u ∈ U := by
  have hfold : ∀ (l : List (Fin g)) (acc : WedgeSpace g k →ₗ[ℝ] WedgeSpace g k),
      (∀ v ∈ U, acc v ∈ U) →
      ∀ v ∈ U, (l.foldl (fun a p ↦ coordWeightProj g k p (w p) ∘ₗ a) acc) v ∈ U := by
    intro l
    induction l with
    | nil => intro acc hacc v hv; exact hacc v hv
    | cons p ps ih =>
      intro acc hacc v hv
      exact ih (coordWeightProj g k p (w p) ∘ₗ acc)
        (fun x hx ↦ coordWeightProj_mem hU_inv p (w p) (hacc x hx)) v hv
  exact hfold (List.finRange g) LinearMap.id (fun _ hv ↦ hv) u hu

/-! ### 2. Weight-Flipping, Weight-Raising, and Highest-Weight Reduction -/

private lemma wedgeBasis_coord {g k : ℕ} (J I : WedgeIdx g k) :
    (wedgeBasis g k J) I = if I = J then 1 else 0 := by
  have hi : (wedgeBasis g k J) I = ⟪wedgeBasis g k I, wedgeBasis g k J⟫_ℝ := by
    simp only [wedgeBasis_def, EuclideanSpace.basisFun_inner]
  rw [hi, orthonormal_iff_ite.mp (wedgeBasis g k).orthonormal]

private lemma exists_nonneg_weight_mem {g k m : ℕ} {U : Submodule ℝ (WedgeSpace g k)}
    (hU_inv : ∀ A, IsSympMat g A → ∀ u ∈ U, wedgeOp g k A u ∈ U)
    {w : Fin g → ℤ} {u : WedgeSpace g k}
    (hw : ∀ p, w p = 1 ∨ w p = 0 ∨ w p = -1) (hu : u ∈ U) (hu0 : u ≠ 0)
    (hsupp : ∀ I, u I ≠ 0 → idxWeight I = w)
    (hcard : (Finset.univ.filter fun p : Fin g ↦ w p ≠ 0).card = m) :
    ∃ (w' : Fin g → ℤ) (u' : WedgeSpace g k),
      (∀ p, w' p = 1 ∨ w' p = 0) ∧ u' ∈ U ∧ u' ≠ 0 ∧
      (∀ I, u' I ≠ 0 → idxWeight I = w') ∧
      (Finset.univ.filter fun p : Fin g ↦ w' p ≠ 0).card = m := by
  have hflip : ∀ (n : ℕ) (w : Fin g → ℤ) (u : WedgeSpace g k),
      (∀ p, w p = 1 ∨ w p = 0 ∨ w p = -1) → u ∈ U → u ≠ 0 →
      (∀ I, u I ≠ 0 → idxWeight I = w) →
      (Finset.univ.filter fun p : Fin g ↦ w p ≠ 0).card = m →
      (Finset.univ.filter fun p : Fin g ↦ w p = -1).card = n →
      ∃ (w' : Fin g → ℤ) (u' : WedgeSpace g k),
        (∀ p, w' p = 1 ∨ w' p = 0) ∧ u' ∈ U ∧ u' ≠ 0 ∧
        (∀ I, u' I ≠ 0 → idxWeight I = w') ∧
        (Finset.univ.filter fun p : Fin g ↦ w' p ≠ 0).card = m := by
    intro n
    induction n with
    | zero =>
      intro w u hw hu hu0 hsupp hcard hneg0
      refine ⟨w, u, fun p ↦ ?_, hu, hu0, hsupp, hcard⟩
      rcases hw p with h1 | h0 | hm1
      · exact Or.inl h1
      · exact Or.inr h0
      · exfalso
        have hmem : p ∈ Finset.univ.filter (fun p : Fin g ↦ w p = -1) := by simp [hm1]
        rw [Finset.card_eq_zero.mp hneg0] at hmem
        exact Finset.notMem_empty p hmem
    | succ n ihn =>
      intro w u hw hu hu0 hsupp hcard hnegn
      have hex_p : ∃ p : Fin g, w p = -1 := by
        have hne : (Finset.univ.filter fun p : Fin g ↦ w p = -1).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨p, hp⟩ := hne
        exact ⟨p, (Finset.mem_filter.mp hp).2⟩
      obtain ⟨p, hp⟩ := hex_p
      let w' := Function.update w p 1
      let R := sympRotMat g p
      let u' := wedgeOp g k R u
      have hu'_mem : u' ∈ U := hU_inv R (isSympMat_sympRotMat g p) u hu
      have hu'_ne : u' ≠ 0 := by
        intro h0
        have hinv := congrArg (wedgeOp g k (sympMatInv R)) h0
        rw [map_zero, ← LinearMap.comp_apply, ← wedgeOp_mul,
          sympMatInv_mul (isSympMat_sympRotMat g p), wedgeOp_one, LinearMap.id_apply] at hinv
        exact hu0 hinv
      have hswap_wt : ∀ (J I : WedgeIdx g k), wedgeMat g k R I J ≠ 0 →
          idxWeight I = Function.update (idxWeight J) p (-idxWeight J p) := by
        intro J I hne0
        let swp := Equiv.swap (⟨p.1, by omega⟩ : Fin (2 * g))
          (⟨p.1, by omega⟩ : Fin (2 * g)).rev
        obtain ⟨s, _, hval⟩ := wedgeOp_signedPermMat_apply_basis g k swp
          (fun j ↦ if j = (⟨p.1, by omega⟩ : Fin (2 * g)).rev then -1 else 1) J
        have hIeq : I.1 = J.1.image swp := by
          by_contra hneq
          have hcoord := congrArg (fun z : WedgeSpace g k ↦ z I) hval
          change (wedgeOp g k R (wedgeBasis g k J)) I = _ at hcoord
          rw [wedgeOp_apply_coord, Finset.sum_eq_single J] at hcoord
          · simp only [wedgeBasis_coord, ↓reduceIte, mul_one, PiLp.smul_apply,
              smul_eq_mul] at hcoord
            have hneI : I ≠ (⟨J.1.image swp, by
                rw [Finset.card_image_of_injective _ swp.injective]; exact J.2⟩ : WedgeIdx g k) :=
              fun h ↦ hneq (congrArg Subtype.val h)
            simp only [hneI, ↓reduceIte, mul_zero] at hcoord
            exact hne0 hcoord
          · intro K _ hKJ; simp [wedgeBasis_coord, hKJ]
          · intro h; exact (h (Finset.mem_univ J)).elim
        funext q
        rw [Function.update_apply]
        split_ifs with hqp
        · subst hqp
          rw [idxWeight_def, idxWeight_def, hIeq]
          have hmem1 : (⟨q.1, by omega⟩ : Fin (2 * g)) ∈ J.1.image swp ↔
              (⟨q.1, by omega⟩ : Fin (2 * g)).rev ∈ J.1 := by
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨x, hx, hsw⟩
              have hxe : x = (⟨q.1, by omega⟩ : Fin (2 * g)).rev := by
                simpa [swp] using congrArg swp hsw
              rwa [← hxe]
            · intro hx; exact ⟨_, hx, by simp [swp]⟩
          have hmem2 : (⟨q.1, by omega⟩ : Fin (2 * g)).rev ∈ J.1.image swp ↔
              (⟨q.1, by omega⟩ : Fin (2 * g)) ∈ J.1 := by
            simp only [Finset.mem_image]
            constructor
            · rintro ⟨x, hx, hsw⟩
              have hxe : x = ⟨q.1, by omega⟩ := by
                simpa [swp] using congrArg swp hsw
              rwa [← hxe]
            · intro hx; exact ⟨_, hx, by simp [swp]⟩
          simp only [hmem1, hmem2]; ring
        · rw [idxWeight_def, idxWeight_def, hIeq]
          have hq1 : (⟨q.1, by omega⟩ : Fin (2 * g)) ≠ ⟨p.1, by omega⟩ := fun h ↦
            hqp (Fin.ext (Fin.mk.inj h))
          have hq2 : (⟨q.1, by omega⟩ : Fin (2 * g)) ≠
              (⟨p.1, by omega⟩ : Fin (2 * g)).rev := fun h ↦ by
            have := congrArg Fin.val h; simp [Fin.val_rev] at this; omega
          have hqr1 : (⟨q.1, by omega⟩ : Fin (2 * g)).rev ≠ ⟨p.1, by omega⟩ :=
            fun h ↦ by have := congrArg Fin.val h; simp [Fin.val_rev] at this; omega
          have hqr2 : (⟨q.1, by omega⟩ : Fin (2 * g)).rev ≠
              (⟨p.1, by omega⟩ : Fin (2 * g)).rev := fun h ↦
            hq1 (by
              rw [← Fin.rev_rev ⟨q.1, by omega⟩, ← Fin.rev_rev ⟨p.1, by omega⟩, h])
          have hfix1 : swp ⟨q.1, by omega⟩ = ⟨q.1, by omega⟩ :=
            Equiv.swap_apply_of_ne_of_ne hq1 hq2
          have hfix2 : swp (⟨q.1, by omega⟩ : Fin (2 * g)).rev =
              (⟨q.1, by omega⟩ : Fin (2 * g)).rev :=
            Equiv.swap_apply_of_ne_of_ne hqr1 hqr2
          have hm1 : (⟨q.1, by omega⟩ : Fin (2 * g)) ∈ J.1.image swp ↔
              (⟨q.1, by omega⟩ : Fin (2 * g)) ∈ J.1 := by
            simp only [Finset.mem_image]
            exact ⟨fun ⟨x, hx, he⟩ ↦ by
              have hxe : x = ⟨q.1, by omega⟩ := by simpa [swp, hfix1] using congrArg swp he
              rwa [← hxe], fun hx ↦ ⟨_, hx, hfix1⟩⟩
          have hm2 : (⟨q.1, by omega⟩ : Fin (2 * g)).rev ∈ J.1.image swp ↔
              (⟨q.1, by omega⟩ : Fin (2 * g)).rev ∈ J.1 := by
            simp only [Finset.mem_image]
            exact ⟨fun ⟨x, hx, he⟩ ↦ by
              have hxe : x = (⟨q.1, by omega⟩ : Fin (2 * g)).rev := by
                simpa [swp, hfix2] using congrArg swp he
              rwa [← hxe], fun hx ↦ ⟨_, hx, hfix2⟩⟩
          simp only [hm1, hm2]
      have hu'_supp : ∀ I, u' I ≠ 0 → idxWeight I = w' := fun I hI ↦ by
        rw [wedgeOp_apply_coord] at hI
        have hex_J : ∃ J : WedgeIdx g k, wedgeMat g k R I J * u J ≠ 0 := by
          by_contra hall; push Not at hall
          exact hI (Finset.sum_eq_zero fun J _ ↦ hall J)
        obtain ⟨J, hJ⟩ := hex_J
        rw [hswap_wt J I (left_ne_zero_of_mul hJ), hsupp J (right_ne_zero_of_mul hJ), hp]
        rfl
      have hw' : ∀ q, w' q = 1 ∨ w' q = 0 ∨ w' q = -1 := fun q ↦ by
        dsimp only [w']; rw [Function.update_apply]; split_ifs
        · exact Or.inl rfl
        · exact hw q
      have hcard' : (Finset.univ.filter fun q : Fin g ↦ w' q ≠ 0).card = m := by
        rw [← hcard]; congr 1; ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, w', Function.update_apply]
        split_ifs with hqp
        · subst hqp; simp [hp]
        · rfl
      have hneg' : (Finset.univ.filter fun q : Fin g ↦ w' q = -1).card = n := by
        have hset : (Finset.univ.filter fun q : Fin g ↦ w' q = -1) =
            (Finset.univ.filter fun q : Fin g ↦ w q = -1).erase p := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, w',
            Function.update_apply]
          by_cases hqp : q = p
          · subst hqp; simp
          · simp [hqp]
        rw [hset, Finset.card_erase_of_mem (by simp [hp]), hnegn]; omega
      exact ihn w' u' hw' hu'_mem hu'_ne hu'_supp hcard' hneg'
  exact hflip _ w u hw hu hu0 hsupp hcard rfl

private lemma transvection_wedgeMat_pair {g k' : ℕ} (J : WedgeIdx g k')
    (p0 q : Fin g) (hqp0 : q ≠ p0)
    (hp0_avail : (⟨p0.1, by omega⟩ : Fin (2 * g)) ∉ J.1 ∧
      (⟨p0.1, by omega⟩ : Fin (2 * g)).rev ∉ J.1)
    (hq_avail : (⟨q.1, by omega⟩ : Fin (2 * g)) ∉ J.1 ∧
      (⟨q.1, by omega⟩ : Fin (2 * g)).rev ∉ J.1) :
    let ip0 : Fin (2 * g) := ⟨p0.1, by omega⟩
    let iq : Fin (2 * g) := ⟨q.1, by omega⟩
    let T := stdTransvectionMat g 1 (Pi.single ip0 1 + Pi.single iq 1)
    ∃ (I' : WedgeIdx g (k' + 2)) (ε : ℝ), ε * ε = 1 ∧
      (∀ x : Fin (2 * g), x ∈ I'.1 ↔ x ∈ J.1 ∨ x = ip0 ∨ x = iq) ∧
      wedgeMat g (k' + 2) T I' (insertPairIdx J p0 hp0_avail) =
        ε * pairSign J p0 hp0_avail ∧
      wedgeMat g (k' + 2) T I' (insertPairIdx J q hq_avail) =
        -(ε * pairSign J q hq_avail) := by
  intro ip0 iq T
  have hp0_av : ip0 ∉ J.1 ∧ ip0.rev ∉ J.1 := hp0_avail
  have hq_av : iq ∉ J.1 ∧ iq.rev ∉ J.1 := hq_avail
  have hip0_ne : ip0 ≠ ip0.rev := by
    intro h; have := congrArg Fin.val h; simp [ip0, Fin.val_rev] at this; omega
  have hip0_iq : ip0 ≠ iq := fun h ↦ hqp0 (Fin.ext (Fin.mk.inj h)).symm
  let v_tr : Fin (2 * g) → ℝ := Pi.single ip0 1 + Pi.single iq 1
  have hT_entry : ∀ i j : Fin (2 * g),
      T i j = (if i = j then (1 : ℝ) else 0) +
        (if i = ip0 ∨ i = iq then (1 : ℝ) else 0) *
        (if j = ip0.rev ∨ j = iq.rev then (1 : ℝ) else 0) := by
    intro i j
    change stdTransvectionMat g 1 v_tr i j = _
    rw [stdTransvectionMat_def]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, one_mul]
    congr 1
    have hvi : v_tr i = if i = ip0 ∨ i = iq then (1 : ℝ) else 0 := by
      simp only [v_tr, Pi.add_apply, Pi.single_apply]
      by_cases h1 : i = ip0
      · subst h1; simp [hip0_iq]
      · by_cases h2 : i = iq
        · subst h2; simp [h1]
        · simp [h1, h2]
    have hJv : -(stdSympMat g *ᵥ v_tr) j =
        if j = ip0.rev ∨ j = iq.rev then (1 : ℝ) else 0 := by
      rw [stdSympMat_mulVec_apply]
      have hvr : v_tr j.rev = if j.rev = ip0 ∨ j.rev = iq then (1 : ℝ) else 0 := by
        simp only [v_tr, Pi.add_apply, Pi.single_apply]
        by_cases h1 : j.rev = ip0
        · rw [h1]; simp [hip0_iq]
        · by_cases h2 : j.rev = iq
          · rw [h2]; simp [hip0_iq.symm]
          · simp [h1, h2]
      rw [hvr]
      have heq1 : j.rev = ip0 ↔ j = ip0.rev :=
        ⟨fun h ↦ by rw [← h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
      have heq2 : j.rev = iq ↔ j = iq.rev :=
        ⟨fun h ↦ by rw [← h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
      simp only [heq1, heq2]
      split_ifs with hj
      · rcases hj with rfl | rfl
        · have hs : stdSympSign g ip0.rev = -1 := by
            simp only [stdSympSign_def, ip0, Fin.val_rev]
            split_ifs with h
            · exfalso; have := p0.2; omega
            · rfl
          rw [hs]; ring
        · have hs : stdSympSign g iq.rev = -1 := by
            simp only [stdSympSign_def, iq, Fin.val_rev]
            split_ifs with h
            · exfalso; have := q.2; omega
            · rfl
          rw [hs]; ring
      · ring
    rw [hvi, hJv]
  let g_pq : Fin (k' + 2) → Fin (2 * g) := fun r ↦
    if h1 : r.1 < k' then wedgeEmb J ⟨r.1, h1⟩
    else if r.1 = k' then ip0
    else iq
  have hg_pq_inj : Function.Injective g_pq := by
    intro r₁ r₂ heq
    dsimp only [g_pq] at heq
    by_cases h1 : r₁.1 < k' <;> by_cases h2 : r₂.1 < k'
    · simp only [h1, h2, ↓reduceDIte] at heq
      exact Fin.ext (Fin.mk.inj ((wedgeEmb J).injective heq))
    · simp only [h1, h2, ↓reduceDIte] at heq
      split_ifs at heq
      · exact (hp0_av.1 (heq ▸ wedgeEmb_mem J _)).elim
      · exact (hq_av.1 (heq ▸ wedgeEmb_mem J _)).elim
    · simp only [h1, h2, ↓reduceDIte] at heq
      split_ifs at heq
      · exact (hp0_av.1 (heq.symm ▸ wedgeEmb_mem J _)).elim
      · exact (hq_av.1 (heq.symm ▸ wedgeEmb_mem J _)).elim
    · simp only [h1, h2, ↓reduceDIte] at heq
      by_cases e1 : r₁.1 = k' <;> by_cases e2 : r₂.1 = k'
      · exact Fin.ext (by omega)
      · simp only [e1, e2, ↓reduceIte] at heq; exact (hip0_iq heq).elim
      · simp only [e1, e2, ↓reduceIte] at heq; exact (hip0_iq heq.symm).elim
      · exact Fin.ext (by omega)
  let I' : WedgeIdx g (k' + 2) := ⟨Finset.univ.image g_pq, by
    rw [Finset.card_image_of_injective _ hg_pq_inj, Finset.card_univ, Fintype.card_fin]⟩
  have hI'_mem : ∀ x : Fin (2 * g), x ∈ I'.1 ↔ x ∈ J.1 ∨ x = ip0 ∨ x = iq := by
    intro x
    simp only [I', Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, rfl⟩
      dsimp only [g_pq]; split_ifs
      · left; exact wedgeEmb_mem J _
      · right; left; rfl
      · right; right; rfl
    · rintro (hx | rfl | rfl)
      · obtain ⟨r, rfl⟩ : x ∈ Set.range (wedgeEmb J) := by rw [range_wedgeEmb]; exact hx
        exact ⟨⟨r.1, by omega⟩, by simp [g_pq, r.2]⟩
      · exact ⟨⟨k', by omega⟩, by simp [g_pq]⟩
      · exact ⟨⟨k' + 1, by omega⟩, by simp [g_pq]⟩
  have hmem_pi' : ∀ r : Fin (k' + 2), ∃ s : Fin (k' + 2), wedgeEmb I' s = g_pq r := fun r ↦ by
    have : g_pq r ∈ Set.range (wedgeEmb I') := by
      rw [range_wedgeEmb]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)
    exact this
  let fpi' : Fin (k' + 2) → Fin (k' + 2) := fun r ↦ Classical.choose (hmem_pi' r)
  have hfpi' : ∀ r, wedgeEmb I' (fpi' r) = g_pq r :=
    fun r ↦ Classical.choose_spec (hmem_pi' r)
  let pi' : Equiv.Perm (Fin (k' + 2)) :=
    Equiv.ofBijective fpi' (Finite.injective_iff_bijective.mp fun r₁ r₂ h ↦
      hg_pq_inj (by rw [← hfpi' r₁, ← hfpi' r₂, h]))
  let ε : ℝ := ((Equiv.Perm.sign pi' : ℤ) : ℝ)
  have hε_sq : ε * ε = 1 := by
    dsimp only [ε]
    rcases Int.units_eq_one_or (Equiv.Perm.sign pi') with h | h <;> simp [h]
  have hip0_eq : (⟨p0.1, by omega⟩ : Fin (2 * g)) = ip0 := rfl
  have hiq_eq : (⟨q.1, by omega⟩ : Fin (2 * g)) = iq := rfl
  refine ⟨I', ε, hε_sq, hI'_mem, ?_, ?_⟩
  · have hsub : T.submatrix g_pq (insertPairFun J p0) =
        ((T.submatrix (wedgeEmb I') (wedgeEmb (insertPairIdx J p0 hp0_avail))).submatrix
          pi' id).submatrix id (insertPairPerm J p0 hp0_avail) := by
      ext r s
      simp only [Matrix.submatrix_apply, id_eq, wedgeEmb_insertPairPerm]
      change T (g_pq r) (insertPairFun J p0 s) =
        T (wedgeEmb I' (fpi' r)) (insertPairFun J p0 s)
      rw [hfpi' r]
    have hdet1 : (T.submatrix g_pq (insertPairFun J p0)).det = 1 := by
      rw [Matrix.det_apply', Finset.sum_eq_single (1 : Equiv.Perm (Fin (k' + 2)))]
      · simp only [map_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.one_apply]
        refine Finset.prod_eq_one fun r _ ↦ ?_
        simp only [Matrix.submatrix_apply, hT_entry, g_pq, insertPairFun_def, hip0_eq]
        by_cases hr : r.1 < k'
        · simp only [hr, ↓reduceDIte, ↓reduceIte]
          have h1 : wedgeEmb J ⟨r.1, hr⟩ ≠ ip0 :=
            fun h ↦ hp0_av.1 (h ▸ wedgeEmb_mem J _)
          have h2 : wedgeEmb J ⟨r.1, hr⟩ ≠ iq :=
            fun h ↦ hq_av.1 (h ▸ wedgeEmb_mem J _)
          simp [h1, h2]
        · by_cases he : r.1 = k'
          · simp only [he, ↓reduceIte]
            have hne2 : ip0 ≠ iq.rev := fun h ↦ by
              have := congrArg Fin.val h; simp [ip0, iq, Fin.val_rev] at this; omega
            simp [hip0_ne, hne2]
          · simp only [hr, he, ↓reduceDIte, ↓reduceIte]
            have hne1 : iq ≠ ip0.rev := fun h ↦ by
              have := congrArg Fin.val h; simp [ip0, iq, Fin.val_rev] at this; omega
            simp [hne1]
      · intro σ _ hσ
        suffices hex : ∃ s : Fin (k' + 2),
            (T.submatrix g_pq (insertPairFun J p0)) (σ s) s = 0 by
          obtain ⟨s, hs⟩ := hex
          exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ s) hs)
        by_cases hfix_lt : ∀ s : Fin (k' + 2), s.1 < k' → σ s = s
        · have hneq_k : σ ⟨k', by omega⟩ ≠ ⟨k', by omega⟩ ∨
              σ ⟨k' + 1, by omega⟩ ≠ ⟨k' + 1, by omega⟩ := by
            by_contra hall; push Not at hall
            apply hσ; ext s
            by_cases hs : s.1 < k'
            · exact congrArg Fin.val (hfix_lt s hs)
            · by_cases he : s.1 = k'
              · have hs_eq : s = ⟨k', by omega⟩ := Fin.ext he
                exact congrArg Fin.val (by rw [hs_eq, hall.1]; rfl)
              · have hs_eq : s = ⟨k' + 1, by omega⟩ := Fin.ext (by have := s.2; dsimp; omega)
                exact congrArg Fin.val (by rw [hs_eq, hall.2]; rfl)
          have hσk_ge : ¬ (σ ⟨k', by omega⟩).1 < k' := fun hlt ↦ by
            have h := hfix_lt ⟨(σ ⟨k', by omega⟩).1, by omega⟩ hlt
            have := congrArg Fin.val (σ.injective h); simp at this; omega
          have hσk1_ge : ¬ (σ ⟨k' + 1, by omega⟩).1 < k' := fun hlt ↦ by
            have h := hfix_lt ⟨(σ ⟨k' + 1, by omega⟩).1, by omega⟩ hlt
            have := congrArg Fin.val (σ.injective h); simp at this; omega
          have hσk_eq : σ ⟨k', by omega⟩ = ⟨k' + 1, by omega⟩ := by
            rcases hneq_k with h1 | h2
            · have hne_v : (σ ⟨k', by omega⟩).1 ≠ k' := fun h ↦ h1 (Fin.ext h)
              have hlt_v := (σ ⟨k', by omega⟩).2
              exact Fin.ext (by dsimp; omega)
            · have h1 : σ ⟨k' + 1, by omega⟩ = ⟨k', by omega⟩ := by
                have hne_v : (σ ⟨k' + 1, by omega⟩).1 ≠ k' + 1 := fun h ↦ h2 (Fin.ext h)
                have hlt_v := (σ ⟨k' + 1, by omega⟩).2
                exact Fin.ext (by dsimp; omega)
              have hne : σ ⟨k', by omega⟩ ≠ σ ⟨k' + 1, by omega⟩ := fun h ↦ by
                have := congrArg Fin.val (σ.injective h); simp at this
              rw [h1] at hne
              have hne_v : (σ ⟨k', by omega⟩).1 ≠ k' := fun h ↦ hne (Fin.ext h)
              have hlt_v := (σ ⟨k', by omega⟩).2
              exact Fin.ext (by dsimp; omega)
          refine ⟨⟨k', by omega⟩, ?_⟩
          have hnlt : ¬ (k' + 1 < k') := by omega
          have hneq : k' + 1 ≠ k' := by omega
          simp only [Matrix.submatrix_apply, hT_entry, hσk_eq, g_pq, insertPairFun_def, hip0_eq,
            hnlt, hneq, lt_irrefl k', ↓reduceDIte, ↓reduceIte]
          have hne3 : ip0 ≠ iq.rev := fun h ↦ by
            have := congrArg Fin.val h; simp [ip0, iq, Fin.val_rev] at this; omega
          simp [hip0_iq.symm, hip0_ne, hne3]
        · push Not at hfix_lt
          obtain ⟨s, hs, hσs⟩ := hfix_lt
          refine ⟨s, ?_⟩
          simp only [Matrix.submatrix_apply, hT_entry, insertPairFun_def, hs, ↓reduceDIte]
          have hnr1 : wedgeEmb J ⟨s.1, hs⟩ ≠ ip0.rev := fun h ↦
            hp0_av.2 (h ▸ wedgeEmb_mem J _)
          have hnr2 : wedgeEmb J ⟨s.1, hs⟩ ≠ iq.rev := fun h ↦
            hq_av.2 (h ▸ wedgeEmb_mem J _)
          have hne_g : g_pq (σ s) ≠ wedgeEmb J ⟨s.1, hs⟩ := fun h ↦ by
            have hgs : g_pq s = wedgeEmb J ⟨s.1, hs⟩ := by simp [g_pq, hs]
            exact hσs (hg_pq_inj (h.trans hgs.symm))
          simp [hne_g, hnr1, hnr2]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsub, Matrix.det_permute', Matrix.det_permute] at hdet1
    rw [wedgeMat_apply]
    have hps := pairSign_sq J p0 hp0_avail
    rw [pairSign_def] at hps ⊢
    set sp0 : ℝ := ((Equiv.Perm.sign (insertPairPerm J p0 hp0_avail) : ℤ) : ℝ)
    have hdet1' : sp0 * (ε * (T.submatrix (wedgeEmb I')
        (wedgeEmb (insertPairIdx J p0 hp0_avail))).det) = 1 := hdet1
    calc (T.submatrix (wedgeEmb I') (wedgeEmb (insertPairIdx J p0 hp0_avail))).det
        = (ε * ε) * (sp0 * sp0) *
            (T.submatrix (wedgeEmb I') (wedgeEmb (insertPairIdx J p0 hp0_avail))).det := by
            rw [hε_sq, hps]; ring
      _ = (ε * sp0) * (sp0 * (ε * (T.submatrix (wedgeEmb I')
            (wedgeEmb (insertPairIdx J p0 hp0_avail))).det)) := by ring
      _ = ε * sp0 := by rw [hdet1', mul_one]
  · have hsub : T.submatrix g_pq (insertPairFun J q) =
        ((T.submatrix (wedgeEmb I') (wedgeEmb (insertPairIdx J q hq_avail))).submatrix
          pi' id).submatrix id (insertPairPerm J q hq_avail) := by
      ext r s
      simp only [Matrix.submatrix_apply, id_eq, wedgeEmb_insertPairPerm]
      change T (g_pq r) (insertPairFun J q s) =
        T (wedgeEmb I' (fpi' r)) (insertPairFun J q s)
      rw [hfpi' r]
    let sw : Equiv.Perm (Fin (k' + 2)) := Equiv.swap ⟨k', by omega⟩ ⟨k' + 1, by omega⟩
    have hsw_ne : (⟨k', by omega⟩ : Fin (k' + 2)) ≠ ⟨k' + 1, by omega⟩ := by
      intro h; have := Fin.mk.inj h; omega
    have hdet1 : (T.submatrix g_pq (insertPairFun J q)).det = -1 := by
      rw [Matrix.det_apply', Finset.sum_eq_single sw]
      · rw [Equiv.Perm.sign_swap hsw_ne]
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
        have hprod1 :
            ∏ r : Fin (k' + 2), (T.submatrix g_pq (insertPairFun J q)) (sw r) r = 1 := by
          refine Finset.prod_eq_one fun r _ ↦ ?_
          simp only [Matrix.submatrix_apply, hT_entry, insertPairFun_def, hiq_eq]
          by_cases hr : r.1 < k'
          · have hr1 : r ≠ ⟨k', by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            have hr2 : r ≠ ⟨k' + 1, by omega⟩ := fun h ↦ by
              have := congrArg Fin.val h; simp at this; omega
            rw [Equiv.swap_apply_of_ne_of_ne hr1 hr2]
            simp only [g_pq, hr, ↓reduceDIte, ↓reduceIte]
            have h1 : wedgeEmb J ⟨r.1, hr⟩ ≠ ip0 :=
              fun h ↦ hp0_av.1 (h ▸ wedgeEmb_mem J _)
            have h2 : wedgeEmb J ⟨r.1, hr⟩ ≠ iq :=
              fun h ↦ hq_av.1 (h ▸ wedgeEmb_mem J _)
            simp [h1, h2]
          · by_cases he : r.1 = k'
            · have hr_eq : r = ⟨k', by omega⟩ := Fin.ext he
              rw [hr_eq]
              have hnlt : ¬ (k' + 1 < k') := by omega
              have hneq : k' + 1 ≠ k' := by omega
              simp only [sw, Equiv.swap_apply_left, g_pq, hnlt, hneq, lt_irrefl k',
                ↓reduceDIte, ↓reduceIte]
              have hne1 : iq ≠ ip0.rev := fun h ↦ by
                have := congrArg Fin.val h; simp [ip0, iq, Fin.val_rev] at this; omega
              have hne2 : iq ≠ iq.rev := fun h ↦ by
                have := congrArg Fin.val h; simp [iq, Fin.val_rev] at this; omega
              simp [hne1, hne2]
            · have hr_eq : r = ⟨k' + 1, by omega⟩ := Fin.ext (by have := r.2; dsimp; omega)
              rw [hr_eq]
              have hnlt : ¬ (k' + 1 < k') := by omega
              have hneq : k' + 1 ≠ k' := by omega
              simp only [sw, Equiv.swap_apply_right, g_pq, hnlt, hneq, lt_irrefl k',
                ↓reduceDIte, ↓reduceIte]
              have hne1 : ip0 ≠ iq.rev := fun h ↦ by
                have := congrArg Fin.val h; simp [ip0, iq, Fin.val_rev] at this; omega
              simp [hne1]
        rw [hprod1]
      · intro σ _ hσ
        suffices hex : ∃ s : Fin (k' + 2),
            (T.submatrix g_pq (insertPairFun J q)) (σ s) s = 0 by
          obtain ⟨s, hs⟩ := hex
          exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ s) hs)
        by_cases hfix_lt : ∀ s : Fin (k' + 2), s.1 < k' → σ s = s
        · have hσk_ge : ¬ (σ ⟨k', by omega⟩).1 < k' := fun hlt ↦ by
            have h := hfix_lt ⟨(σ ⟨k', by omega⟩).1, by omega⟩ hlt
            have := congrArg Fin.val (σ.injective h); simp at this; omega
          have hσk1_ge : ¬ (σ ⟨k' + 1, by omega⟩).1 < k' := fun hlt ↦ by
            have h := hfix_lt ⟨(σ ⟨k' + 1, by omega⟩).1, by omega⟩ hlt
            have := congrArg Fin.val (σ.injective h); simp at this; omega
          have hσk_eq : σ ⟨k', by omega⟩ = ⟨k', by omega⟩ := by
            by_contra hne
            have h1 : σ ⟨k', by omega⟩ = ⟨k' + 1, by omega⟩ := by
              have hne_v : (σ ⟨k', by omega⟩).1 ≠ k' := fun h ↦ hne (Fin.ext h)
              have hlt_v := (σ ⟨k', by omega⟩).2
              exact Fin.ext (by dsimp; omega)
            have h2 : σ ⟨k' + 1, by omega⟩ = ⟨k', by omega⟩ := by
              have hne' : σ ⟨k' + 1, by omega⟩ ≠ σ ⟨k', by omega⟩ := fun h ↦ by
                have := congrArg Fin.val (σ.injective h); simp at this
              rw [h1] at hne'
              have hne_v : (σ ⟨k' + 1, by omega⟩).1 ≠ k' + 1 := fun h ↦ hne' (Fin.ext h)
              have hlt_v := (σ ⟨k' + 1, by omega⟩).2
              exact Fin.ext (by dsimp; omega)
            apply hσ; ext s
            by_cases hs : s.1 < k'
            · have hs1 : s ≠ ⟨k', by omega⟩ := fun h ↦ by
                have := congrArg Fin.val h; simp at this; omega
              have hs2 : s ≠ ⟨k' + 1, by omega⟩ := fun h ↦ by
                have := congrArg Fin.val h; simp at this; omega
              rw [hfix_lt s hs, Equiv.swap_apply_of_ne_of_ne hs1 hs2]
            · by_cases he : s.1 = k'
              · have hs_eq : s = ⟨k', by omega⟩ := Fin.ext he; rw [hs_eq]; simp [sw, h1]
              · have hs_eq : s = ⟨k' + 1, by omega⟩ := Fin.ext (by have := s.2; dsimp; omega)
                rw [hs_eq]; simp [sw, h2]
          refine ⟨⟨k', by omega⟩, ?_⟩
          simp only [Matrix.submatrix_apply, hT_entry, hσk_eq, g_pq, insertPairFun_def, hiq_eq,
            lt_irrefl k', ↓reduceDIte, ↓reduceIte]
          have hne1 : iq ≠ ip0.rev := fun h ↦ by
            have := congrArg Fin.val h; simp [ip0, iq, Fin.val_rev] at this; omega
          have hne2 : iq ≠ iq.rev := fun h ↦ by
            have := congrArg Fin.val h; simp [iq, Fin.val_rev] at this; omega
          simp [hip0_iq, hne1, hne2]
        · push Not at hfix_lt
          obtain ⟨s, hs, hσs⟩ := hfix_lt
          refine ⟨s, ?_⟩
          simp only [Matrix.submatrix_apply, hT_entry, insertPairFun_def, hs, ↓reduceDIte]
          have hnr1 : wedgeEmb J ⟨s.1, hs⟩ ≠ ip0.rev := fun h ↦
            hp0_av.2 (h ▸ wedgeEmb_mem J _)
          have hnr2 : wedgeEmb J ⟨s.1, hs⟩ ≠ iq.rev := fun h ↦
            hq_av.2 (h ▸ wedgeEmb_mem J _)
          have hne_g : g_pq (σ s) ≠ wedgeEmb J ⟨s.1, hs⟩ := fun h ↦ by
            have hgs : g_pq s = wedgeEmb J ⟨s.1, hs⟩ := by simp [g_pq, hs]
            exact hσs (hg_pq_inj (h.trans hgs.symm))
          simp [hne_g, hnr1, hnr2]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hsub, Matrix.det_permute', Matrix.det_permute] at hdet1
    rw [wedgeMat_apply]
    have hps := pairSign_sq J q hq_avail
    rw [pairSign_def] at hps ⊢
    set sq : ℝ := ((Equiv.Perm.sign (insertPairPerm J q hq_avail) : ℤ) : ℝ)
    have hdet1' : sq * (ε * (T.submatrix (wedgeEmb I')
        (wedgeEmb (insertPairIdx J q hq_avail))).det) = -1 := hdet1
    calc (T.submatrix (wedgeEmb I') (wedgeEmb (insertPairIdx J q hq_avail))).det
        = (ε * ε) * (sq * sq) *
            (T.submatrix (wedgeEmb I') (wedgeEmb (insertPairIdx J q hq_avail))).det := by
            rw [hε_sq, hps]; ring
      _ = (ε * sq) * (sq * (ε * (T.submatrix (wedgeEmb I')
            (wedgeEmb (insertPairIdx J q hq_avail))).det)) := by ring
      _ = -(ε * sq) := by rw [hdet1']; ring

private lemma exists_higher_weight_of_pair {g k' m : ℕ} (hkg : k' + 2 ≤ g)
    {U : Submodule ℝ (WedgeSpace g (k' + 2))} (hU_le : U ≤ wedgeFund g (k' + 2) hkg)
    (hU_inv : ∀ A, IsSympMat g A → ∀ u ∈ U, wedgeOp g (k' + 2) A u ∈ U)
    {w : Fin g → ℤ} {u : WedgeSpace g (k' + 2)} (hu_mem : u ∈ U)
    (hu_supp : ∀ I, u I ≠ 0 → idxWeight I = w)
    (hw_card : (Finset.univ.filter fun p : Fin g ↦ w p ≠ 0).card = m)
    {Istar : WedgeIdx g (k' + 2)} (hIstar : u Istar ≠ 0) {p0 : Fin g}
    (hp0_in : (⟨p0.1, by omega⟩ : Fin (2 * g)) ∈ Istar.1)
    (hp0_rev_in : (⟨p0.1, by omega⟩ : Fin (2 * g)).rev ∈ Istar.1) :
    ∃ (w' : Fin g → ℤ) (u' : WedgeSpace g (k' + 2)),
      (∀ p, w' p = 1 ∨ w' p = 0 ∨ w' p = -1) ∧ u' ∈ U ∧ u' ≠ 0 ∧
      (∀ I, u' I ≠ 0 → idxWeight I = w') ∧
      (Finset.univ.filter fun p : Fin g ↦ w' p ≠ 0).card = m + 2 := by
  have hw_Istar : idxWeight Istar = w := hu_supp Istar hIstar
  let ip0 : Fin (2 * g) := ⟨p0.1, by omega⟩
  have hip0_ne : ip0 ≠ ip0.rev := by
    intro h; have := congrArg Fin.val h; simp [ip0, Fin.val_rev] at this; omega
  let J : WedgeIdx g k' := ⟨(Istar.1.erase ip0).erase ip0.rev, by
    have hr : ip0.rev ∈ Istar.1.erase ip0 := Finset.mem_erase.mpr ⟨hip0_ne.symm, hp0_rev_in⟩
    rw [Finset.card_erase_of_mem hr, Finset.card_erase_of_mem hp0_in, Istar.2]; omega⟩
  have hJ_not : ∀ p : Fin g, (⟨p.1, by omega⟩ : Fin (2 * g)) ∈ J.1 ↔
      (⟨p.1, by omega⟩ : Fin (2 * g)) ∈ Istar.1 ∧ p ≠ p0 := fun p ↦ by
    simp only [J, Finset.mem_erase]
    have hne_rev : (⟨p.1, by omega⟩ : Fin (2 * g)) ≠ ip0.rev := fun h ↦ by
      have := congrArg Fin.val h; simp [ip0, Fin.val_rev] at this; omega
    simp [hne_rev, ip0, Fin.ext_iff, and_comm]
  have hJ_not_rev : ∀ p : Fin g, (⟨p.1, by omega⟩ : Fin (2 * g)).rev ∈ J.1 ↔
      (⟨p.1, by omega⟩ : Fin (2 * g)).rev ∈ Istar.1 ∧ p ≠ p0 := fun p ↦ by
    simp only [J, Finset.mem_erase]
    have hne_ip0 : (⟨p.1, by omega⟩ : Fin (2 * g)).rev ≠ ip0 := fun h ↦ by
      have := congrArg Fin.val h; simp [ip0, Fin.val_rev] at this; omega
    have hrev_eq : (⟨p.1, by omega⟩ : Fin (2 * g)).rev ≠ ip0.rev ↔ p ≠ p0 := by
      constructor
      · intro h heq; subst heq; exact h rfl
      · intro h heq
        have := congrArg Fin.rev heq
        rw [Fin.rev_rev, Fin.rev_rev] at this
        exact h (Fin.ext (Fin.mk.inj this))
    simp [hne_ip0, hrev_eq, and_comm]
  have hp0_avail : (⟨p0.1, by omega⟩ : Fin (2 * g)) ∉ J.1 ∧
      (⟨p0.1, by omega⟩ : Fin (2 * g)).rev ∉ J.1 := by
    simp [hJ_not, hJ_not_rev]
  have hIstar_eq : insertPairIdx J p0 hp0_avail = Istar := by
    apply Subtype.ext; ext x
    rw [mem_insertPairIdx_iff]
    simp only [J, Finset.mem_erase, ip0]
    constructor
    · rintro (⟨_, _, hx⟩ | rfl | rfl)
      · exact hx
      · exact hp0_in
      · exact hp0_rev_in
    · intro hx
      by_cases h1 : x = ip0; · right; left; exact h1
      by_cases h2 : x = ip0.rev; · right; right; exact h2
      left; exact ⟨h2, h1, hx⟩
  let AJ : Finset (Fin g) := Finset.univ.filter fun p : Fin g ↦
    (⟨p.1, by omega⟩ : Fin (2 * g)) ∉ J.1 ∧ (⟨p.1, by omega⟩ : Fin (2 * g)).rev ∉ J.1
  have hAJ_card : 2 ≤ AJ.card := by
    have hcompl : (Finset.univ \ AJ).card ≤ k' := by
      let f : Fin g → Fin (2 * g) := fun p ↦
        if (⟨p.1, by omega⟩ : Fin (2 * g)) ∈ J.1 then ⟨p.1, by omega⟩
        else (⟨p.1, by omega⟩ : Fin (2 * g)).rev
      have hf_inj : Set.InjOn f ↑(Finset.univ \ AJ : Finset (Fin g)) := by
        intro p₁ _ p₂ _ heq
        dsimp only [f] at heq
        split_ifs at heq with h1 h2 h2
        · exact Fin.ext (Fin.mk.inj heq)
        · have := congrArg Fin.val heq; simp [Fin.val_rev] at this; omega
        · have := congrArg Fin.val heq; simp [Fin.val_rev] at this; omega
        · have := congrArg Fin.rev heq
          rw [Fin.rev_rev, Fin.rev_rev] at this
          exact Fin.ext (Fin.mk.inj this)
      have hf_mem : ∀ p ∈ Finset.univ \ AJ, f p ∈ J.1 := by
        intro p hp
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, AJ, Finset.mem_filter,
          not_and_or, not_not] at hp
        dsimp only [f]
        split_ifs with h1
        · exact h1
        · rcases hp with h | h
          · exact (h1 h).elim
          · exact h
      calc (Finset.univ \ AJ).card = ((Finset.univ \ AJ).image f).card :=
            (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ J.1.card := Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
        _ = k' := J.2
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ AJ)
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    omega
  have hcontr : wedgePairSum g k' J u = 0 :=
    wedgePairSum_eq_zero_of_mem_wedgeFund hkg J (hU_le hu_mem)
  have hex_q : ∃ (q : Fin g) (hq : (⟨q.1, by omega⟩ : Fin (2 * g)) ∉ J.1 ∧
      (⟨q.1, by omega⟩ : Fin (2 * g)).rev ∉ J.1), q ≠ p0 ∧
      pairSign J p0 hp0_avail * u (insertPairIdx J p0 hp0_avail) ≠
        pairSign J q hq * u (insertPairIdx J q hq) := by
    by_contra hall
    push Not at hall
    let c0 : ℝ := pairSign J p0 hp0_avail * u (insertPairIdx J p0 hp0_avail)
    have hc0_ne : c0 ≠ 0 := by
      refine mul_ne_zero ?_ (by rwa [hIstar_eq])
      intro h0
      have := pairSign_sq J p0 hp0_avail
      rw [h0, zero_mul] at this; norm_num at this
    have hsum_eq : wedgePairSum g k' J u = (AJ.card : ℝ) * c0 := by
      rw [wedgePairSum_apply]
      have hcongr : ∀ p ∈ AJ,
          (if hp : (⟨p.1, by omega⟩ : Fin (2 * g)) ∉ J.1 ∧
              (⟨p.1, by omega⟩ : Fin (2 * g)).rev ∉ J.1
            then pairSign J p hp * u (insertPairIdx J p hp) else 0) = c0 := by
        intro p hp
        have hp' := (Finset.mem_filter.mp hp).2
        simp only [hp']
        by_cases hqp : p = p0
        · subst hqp; rfl
        · exact (hall p hp' hqp).symm
      calc ∑ p : Fin g, (if hp : (⟨p.1, by omega⟩ : Fin (2 * g)) ∉ J.1 ∧
              (⟨p.1, by omega⟩ : Fin (2 * g)).rev ∉ J.1
            then pairSign J p hp * u (insertPairIdx J p hp) else 0)
          = ∑ p ∈ AJ, (if hp : (⟨p.1, by omega⟩ : Fin (2 * g)) ∉ J.1 ∧
              (⟨p.1, by omega⟩ : Fin (2 * g)).rev ∉ J.1
            then pairSign J p hp * u (insertPairIdx J p hp) else 0) :=
              (Finset.sum_subset (Finset.subset_univ AJ) fun p _ hnot ↦ by
                have hp' : ¬ ((⟨p.1, by omega⟩ : Fin (2 * g)) ∉ J.1 ∧
                    (⟨p.1, by omega⟩ : Fin (2 * g)).rev ∉ J.1) := by
                  simpa [AJ] using hnot
                simp [hp']).symm
        _ = ∑ _p ∈ AJ, c0 := Finset.sum_congr rfl hcongr
        _ = (AJ.card : ℝ) * c0 := by simp [nsmul_eq_mul]
    rw [hsum_eq] at hcontr
    have hcard_pos : (AJ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact hc0_ne ((mul_eq_zero.mp hcontr).resolve_left hcard_pos)
  obtain ⟨q, hq_avail, hqp0, hdiff_ne⟩ := hex_q
  have hwp0 : w p0 = 0 := by
    rw [← hw_Istar, idxWeight_def]; simp [hp0_in, hp0_rev_in]
  have hwq : w q = 0 := by
    rw [← hw_Istar, idxWeight_def]
    have hq1 : (⟨q.1, by omega⟩ : Fin (2 * g)) ∉ Istar.1 := fun h ↦
      hq_avail.1 ((hJ_not q).mpr ⟨h, hqp0⟩)
    have hq2 : (⟨q.1, by omega⟩ : Fin (2 * g)).rev ∉ Istar.1 := fun h ↦
      hq_avail.2 ((hJ_not_rev q).mpr ⟨h, hqp0⟩)
    simp [hq1, hq2]
  let iq : Fin (2 * g) := ⟨q.1, by omega⟩
  have hip0_iq : ip0 ≠ iq := fun h ↦ hqp0 (Fin.ext (Fin.mk.inj h)).symm
  let v_tr : Fin (2 * g) → ℝ := Pi.single ip0 1 + Pi.single iq 1
  let T := stdTransvectionMat g 1 v_tr
  have hT_symp : IsSympMat g T := isSympMat_stdTransvectionMat g 1 v_tr
  have hT_entry : ∀ i j : Fin (2 * g),
      T i j = (if i = j then (1 : ℝ) else 0) +
        (if i = ip0 ∨ i = iq then (1 : ℝ) else 0) *
        (if j = ip0.rev ∨ j = iq.rev then (1 : ℝ) else 0) := by
    intro i j
    change stdTransvectionMat g 1 v_tr i j = _
    rw [stdTransvectionMat_def]
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, one_mul]
    congr 1
    have hvi : v_tr i = if i = ip0 ∨ i = iq then (1 : ℝ) else 0 := by
      simp only [v_tr, Pi.add_apply, Pi.single_apply]
      by_cases h1 : i = ip0
      · subst h1; simp [hip0_iq]
      · by_cases h2 : i = iq
        · subst h2; simp [h1]
        · simp [h1, h2]
    have hJv : -(stdSympMat g *ᵥ v_tr) j =
        if j = ip0.rev ∨ j = iq.rev then (1 : ℝ) else 0 := by
      rw [stdSympMat_mulVec_apply]
      have hvr : v_tr j.rev = if j.rev = ip0 ∨ j.rev = iq then (1 : ℝ) else 0 := by
        simp only [v_tr, Pi.add_apply, Pi.single_apply]
        by_cases h1 : j.rev = ip0
        · rw [h1]; simp [hip0_iq]
        · by_cases h2 : j.rev = iq
          · rw [h2]; simp [hip0_iq.symm]
          · simp [h1, h2]
      rw [hvr]
      have heq1 : j.rev = ip0 ↔ j = ip0.rev :=
        ⟨fun h ↦ by rw [← h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
      have heq2 : j.rev = iq ↔ j = iq.rev :=
        ⟨fun h ↦ by rw [← h, Fin.rev_rev], fun h ↦ by rw [h, Fin.rev_rev]⟩
      simp only [heq1, heq2]
      split_ifs with hj
      · rcases hj with rfl | rfl
        · have hs : stdSympSign g ip0.rev = -1 := by
            simp only [stdSympSign_def, ip0, Fin.val_rev]
            split_ifs with h
            · exfalso; have := p0.2; omega
            · rfl
          rw [hs]; ring
        · have hs : stdSympSign g iq.rev = -1 := by
            simp only [stdSympSign_def, iq, Fin.val_rev]
            split_ifs with h
            · exfalso; have := q.2; omega
            · rfl
          rw [hs]; ring
      · ring
    rw [hvi, hJv]
  obtain ⟨I', ε, hε_sq, hI'_mem, hmat_p0, hmat_q⟩ :=
    transvection_wedgeMat_pair J p0 q hqp0 hp0_avail hq_avail
  have hI'_mem' : ∀ x : Fin (2 * g), x ∈ I'.1 ↔ x ∈ J.1 ∨ x = ip0 ∨ x = iq := hI'_mem
  have hmat_other : ∀ K : WedgeIdx g (k' + 2), u K ≠ 0 →
      K ≠ insertPairIdx J p0 hp0_avail → K ≠ insertPairIdx J q hq_avail →
      wedgeMat g (k' + 2) T I' K = 0 := by
    intro K huK hKp hKq
    rw [wedgeMat_apply]
    by_cases hex_col : ∃ s : Fin (k' + 2),
        wedgeEmb K s ≠ ip0.rev ∧ wedgeEmb K s ≠ iq.rev ∧ wedgeEmb K s ∉ I'.1
    · obtain ⟨s, hs1, hs2, hs3⟩ := hex_col
      refine Matrix.det_eq_zero_of_column_eq_zero s fun r ↦ ?_
      simp only [Matrix.submatrix_apply, hT_entry]
      have hne : wedgeEmb I' r ≠ wedgeEmb K s := fun h ↦ hs3 (h ▸ wedgeEmb_mem I' r)
      simp [hne, hs1, hs2]
    · push Not at hex_col
      have hsub : K.1 \ {ip0.rev, iq.rev} ⊆ I'.1 := fun x hx ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        obtain ⟨s, rfl⟩ : x ∈ Set.range (wedgeEmb K) := by rw [range_wedgeEmb]; exact hx.1
        exact hex_col s hx.2.1 hx.2.2
      have hKwt : idxWeight K = w := hu_supp K huK
      by_cases hboth : ip0.rev ∈ K.1 ∧ iq.rev ∈ K.1
      · obtain ⟨s1, hs1⟩ : ip0.rev ∈ Set.range (wedgeEmb K) := by
          rw [range_wedgeEmb]; exact hboth.1
        obtain ⟨s2, hs2⟩ : iq.rev ∈ Set.range (wedgeEmb K) := by
          rw [range_wedgeEmb]; exact hboth.2
        have hsne : s1 ≠ s2 := fun h ↦ by
          have := congrArg (wedgeEmb K) h
          rw [hs1, hs2] at this
          have := congrArg Fin.rev this; rw [Fin.rev_rev, Fin.rev_rev] at this
          exact hip0_iq this
        refine Matrix.det_zero_of_column_eq hsne fun r ↦ ?_
        simp only [Matrix.submatrix_apply, hT_entry, hs1, hs2]
        have hnr1 : wedgeEmb I' r ≠ ip0.rev := fun h ↦ by
          have hm := (hI'_mem' _).mp (h ▸ wedgeEmb_mem I' r)
          rcases hm with hj | h1 | h2
          · exact hp0_avail.2 hj
          · exact hip0_ne h1.symm
          · have := congrArg Fin.val h2; simp [ip0, iq, Fin.val_rev] at this; omega
        have hnr2 : wedgeEmb I' r ≠ iq.rev := fun h ↦ by
          have hm := (hI'_mem' _).mp (h ▸ wedgeEmb_mem I' r)
          rcases hm with hj | h1 | h2
          · exact hq_avail.2 hj
          · have := congrArg Fin.val h1; simp [ip0, iq, Fin.val_rev] at this; omega
          · have := congrArg Fin.val h2; simp [iq, Fin.val_rev] at this; omega
        simp [hnr1, hnr2]
      · exfalso
        have hp_iff : ip0 ∈ K.1 ↔ ip0.rev ∈ K.1 := by
          have h := congrFun hKwt p0; rw [hwp0, idxWeight_def] at h
          by_cases h1 : ip0 ∈ K.1 <;> by_cases h2 : ip0.rev ∈ K.1 <;>
            simp [ip0, h1, h2] at h ⊢
        have hq_iff : iq ∈ K.1 ↔ iq.rev ∈ K.1 := by
          have h := congrFun hKwt q; rw [hwq, idxWeight_def] at h
          by_cases h1 : iq ∈ K.1 <;> by_cases h2 : iq.rev ∈ K.1 <;>
            simp [iq, h1, h2] at h ⊢
        by_cases hpK : ip0.rev ∈ K.1
        · have hqK : iq.rev ∉ K.1 := fun h ↦ hboth ⟨hpK, h⟩
          have hqK' : iq ∉ K.1 := fun h ↦ hqK (hq_iff.mp h)
          have hKsub : K.1 ⊆ (insertPairIdx J p0 hp0_avail).1 := fun x hx ↦ by
            rw [mem_insertPairIdx_iff]
            by_cases hx1 : x = ip0.rev; · right; right; exact hx1
            have hx2 : x ≠ iq.rev := fun h ↦ hqK (h ▸ hx)
            have hxI' := hsub (Finset.mem_sdiff.mpr ⟨hx, by simp [hx1, hx2]⟩)
            rcases (hI'_mem' x).mp hxI' with hJ | h1 | h2
            · left; exact hJ
            · right; left; exact h1
            · exact (hqK' (h2 ▸ hx)).elim
          exact hKp (Subtype.ext (Finset.eq_of_subset_of_card_le hKsub
            (by rw [K.2, (insertPairIdx _ _ _).2])))
        · by_cases hqK : iq.rev ∈ K.1
          · have hpK' : ip0 ∉ K.1 := fun h ↦ hpK (hp_iff.mp h)
            have hKsub : K.1 ⊆ (insertPairIdx J q hq_avail).1 := fun x hx ↦ by
              rw [mem_insertPairIdx_iff]
              by_cases hx1 : x = iq.rev; · right; right; exact hx1
              have hx2 : x ≠ ip0.rev := fun h ↦ hpK (h ▸ hx)
              have hxI' := hsub (Finset.mem_sdiff.mpr ⟨hx, by simp [hx1, hx2]⟩)
              rcases (hI'_mem' x).mp hxI' with hJ | h1 | h2
              · left; exact hJ
              · exact (hpK' (h1 ▸ hx)).elim
              · right; left; exact h2
            exact hKq (Subtype.ext (Finset.eq_of_subset_of_card_le hKsub
              (by rw [K.2, (insertPairIdx _ _ _).2])))
          · have hpK' : ip0 ∉ K.1 := fun h ↦ hpK (hp_iff.mp h)
            have hqK' : iq ∉ K.1 := fun h ↦ hqK (hq_iff.mp h)
            have hKsub : K.1 ⊆ J.1 := fun x hx ↦ by
              have hx1 : x ≠ ip0.rev := fun h ↦ hpK (h ▸ hx)
              have hx2 : x ≠ iq.rev := fun h ↦ hqK (h ▸ hx)
              have hxI' := hsub (Finset.mem_sdiff.mpr ⟨hx, by simp [hx1, hx2]⟩)
              rcases (hI'_mem' x).mp hxI' with hJ | h1 | h2
              · exact hJ
              · exact (hpK' (h1 ▸ hx)).elim
              · exact (hqK' (h2 ▸ hx)).elim
            have hle := Finset.card_le_card hKsub
            rw [K.2, J.2] at hle; omega
  have hTu_ne : (wedgeOp g (k' + 2) T u) I' ≠ 0 := by
    rw [wedgeOp_apply_coord]
    have hIpq_ne : insertPairIdx J p0 hp0_avail ≠ insertPairIdx J q hq_avail := fun h ↦ by
      have hm : ip0 ∈ (insertPairIdx J p0 hp0_avail).1 :=
        (mem_insertPairIdx_iff _ _ _ _).mpr (Or.inr (Or.inl rfl))
      rw [h, mem_insertPairIdx_iff] at hm
      rcases hm with hJ | h1 | h2
      · exact hp0_avail.1 hJ
      · exact hip0_iq h1
      · have := congrArg Fin.val h2; simp [ip0, Fin.val_rev] at this; omega
    have hsum : ∑ K : WedgeIdx g (k' + 2), wedgeMat g (k' + 2) T I' K * u K =
        wedgeMat g (k' + 2) T I' (insertPairIdx J p0 hp0_avail) *
          u (insertPairIdx J p0 hp0_avail) +
        wedgeMat g (k' + 2) T I' (insertPairIdx J q hq_avail) *
          u (insertPairIdx J q hq_avail) := by
      rw [← Finset.sum_subset
        (Finset.subset_univ {insertPairIdx J p0 hp0_avail, insertPairIdx J q hq_avail})]
      · exact Finset.sum_pair hIpq_ne
      · intro K _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        by_cases huK : u K = 0
        · rw [huK, mul_zero]
        · rw [hmat_other K huK hnot.1 hnot.2, zero_mul]
    rw [hsum, hmat_p0, hmat_q]
    intro h0
    have hfac : ε * (pairSign J p0 hp0_avail * u (insertPairIdx J p0 hp0_avail) -
        pairSign J q hq_avail * u (insertPairIdx J q hq_avail)) = 0 := by linarith
    have hε_ne : ε ≠ 0 := by
      intro hz; rw [hz, zero_mul] at hε_sq; norm_num at hε_sq
    exact hdiff_ne (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hε_ne))
  let w' := idxWeight I'
  have hw'_eq : ∀ p : Fin g, w' p = if p = p0 ∨ p = q then 1 else w p := fun p ↦ by
    dsimp only [w']; rw [idxWeight_def]
    by_cases hp1 : p = p0
    · subst hp1
      have hm1 : ip0 ∈ I'.1 := (hI'_mem' _).mpr (Or.inr (Or.inl rfl))
      have hm2 : ip0.rev ∉ I'.1 := fun h ↦ by
        rcases (hI'_mem' _).mp h with hJ | h1 | h2
        · exact hp0_avail.2 hJ
        · exact hip0_ne h1.symm
        · have := congrArg Fin.val h2
          simp only [ip0, iq, Fin.val_rev] at this; have := p.2; have := q.2; omega
      simp [ip0, hm1, hm2]
    · by_cases hp2 : p = q
      · subst hp2
        have hm1 : iq ∈ I'.1 := (hI'_mem' _).mpr (Or.inr (Or.inr rfl))
        have hm2 : iq.rev ∉ I'.1 := fun h ↦ by
          rcases (hI'_mem' _).mp h with hJ | h1 | h2
          · exact hq_avail.2 hJ
          · have := congrArg Fin.val h1
            simp only [ip0, iq, Fin.val_rev] at this; have := p0.2; have := p.2; omega
          · have := congrArg Fin.val h2
            simp only [iq, Fin.val_rev] at this; have := p.2; omega
        simp [iq, hm1, hm2]
      · have hm1 : (⟨p.1, by omega⟩ : Fin (2 * g)) ∈ I'.1 ↔
            (⟨p.1, by omega⟩ : Fin (2 * g)) ∈ Istar.1 := by
          rw [hI'_mem', hJ_not]
          have hne1 : (⟨p.1, by omega⟩ : Fin (2 * g)) ≠ ip0 :=
            fun h ↦ hp1 (Fin.ext (Fin.mk.inj h))
          have hne2 : (⟨p.1, by omega⟩ : Fin (2 * g)) ≠ iq :=
            fun h ↦ hp2 (Fin.ext (Fin.mk.inj h))
          simp [hp1, hne1, hne2]
        have hm2 : (⟨p.1, by omega⟩ : Fin (2 * g)).rev ∈ I'.1 ↔
            (⟨p.1, by omega⟩ : Fin (2 * g)).rev ∈ Istar.1 := by
          rw [hI'_mem', hJ_not_rev]
          have hne1 : (⟨p.1, by omega⟩ : Fin (2 * g)).rev ≠ ip0 := fun h ↦ by
            have := congrArg Fin.val h; simp [ip0, Fin.val_rev] at this; have := p.2; omega
          have hne2 : (⟨p.1, by omega⟩ : Fin (2 * g)).rev ≠ iq := fun h ↦ by
            have := congrArg Fin.val h; simp [iq, Fin.val_rev] at this; have := p.2; omega
          simp [hp1, hne1, hne2]
        simp only [hp1, hp2, or_self, ↓reduceIte, hm1, hm2]
        exact congrFun hw_Istar p
  have hw'_card : (Finset.univ.filter fun p : Fin g ↦ w' p ≠ 0).card = m + 2 := by
    have hset : (Finset.univ.filter fun p : Fin g ↦ w' p ≠ 0) =
        insert p0 (insert q (Finset.univ.filter fun p : Fin g ↦ w p ≠ 0)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hw'_eq p]
      by_cases h1 : p = p0
      · subst h1; simp
      · by_cases h2 : p = q
        · subst h2; simp [h1]
        · simp [h1, h2]
    rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, hw_card]
    · simp [hwq]
    · simp [hqp0.symm, hwp0]
  have hw'_cases : ∀ p, w' p = 1 ∨ w' p = 0 ∨ w' p = -1 := fun p ↦ idxWeight_cases I' p
  let u' := weightProj g (k' + 2) w' (wedgeOp g (k' + 2) T u)
  refine ⟨w', u', hw'_cases, weightProj_mem hU_inv w' (hU_inv T hT_symp u hu_mem), ?_, ?_,
    hw'_card⟩
  · intro h0
    have := congrArg (fun z : WedgeSpace g (k' + 2) ↦ z I') h0
    simp only [u', weightProj_coord hw'_cases, w', ↓reduceIte] at this
    exact hTu_ne this
  · intro K hK
    rw [weightProj_coord hw'_cases] at hK
    by_contra hne
    simp only [hne, ↓reduceIte] at hK
    exact hK rfl

private lemma topWedgeBasis_mem_of_max_weight {g k : ℕ} (hkg : k ≤ g)
    {U : Submodule ℝ (WedgeSpace g k)}
    (hU_inv : ∀ A, IsSympMat g A → ∀ u ∈ U, wedgeOp g k A u ∈ U)
    {w : Fin g → ℤ} {u : WedgeSpace g k} (hw : ∀ p, w p = 1 ∨ w p = 0)
    (hu_mem : u ∈ U) (hu_ne : u ≠ 0) (hu_supp : ∀ I, u I ≠ 0 → idxWeight I = w)
    (hw_card : (Finset.univ.filter fun p : Fin g ↦ w p ≠ 0).card = k) :
    wedgeBasis g k (topWedgeIdx g k hkg) ∈ U := by
  let S_w : Finset (Fin g) := Finset.univ.filter fun p : Fin g ↦ w p = 1
  have hSw_card : S_w.card = k := by
    have heq : S_w = Finset.univ.filter (fun p : Fin g ↦ w p ≠ 0) := by
      ext p; simp only [S_w, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hw p with h | h <;> simp [h]
    rw [heq, hw_card]
  let Iw : WedgeIdx g k := ⟨S_w.image (fun p : Fin g ↦ (⟨p.1, by omega⟩ : Fin (2 * g))), by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (Fin.mk.inj h)), hSw_card]⟩
  have huniq : ∀ I : WedgeIdx g k, idxWeight I = w → I = Iw := fun I hI ↦ by
    apply Subtype.ext
    refine (Finset.eq_of_subset_of_card_le ?_ (by rw [Iw.2, I.2])).symm
    intro x hx
    simp only [Iw, Finset.mem_image, S_w, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨p, hwp, rfl⟩
    have h := congrFun hI p
    rw [hwp, idxWeight_def] at h
    by_contra hnot
    by_cases hrev : (⟨p.1, by omega⟩ : Fin (2 * g)).rev ∈ I.1 <;> simp [hnot, hrev] at h
  have hu_eq : u = u Iw • wedgeBasis g k Iw := by
    have hrepr : u = ∑ I : WedgeIdx g k, u I • wedgeBasis g k I := by
      simpa only [wedgeBasis_def, EuclideanSpace.basisFun_inner] using
        ((wedgeBasis g k).sum_repr' u).symm
    conv_lhs => rw [hrepr]
    rw [Finset.sum_eq_single Iw]
    · intro I _ hI
      by_cases huI : u I = 0
      · simp [huI]
      · exact (hI (huniq I (hu_supp I huI))).elim
    · intro h; exact (h (Finset.mem_univ Iw)).elim
  have huIw_ne : u Iw ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hu_eq; exact hu_ne hu_eq
  have hIw_mem : wedgeBasis g k Iw ∈ U := by
    have h : (u Iw)⁻¹ • (u Iw • wedgeBasis g k Iw) ∈ U := by
      rw [← hu_eq]; exact U.smul_mem (u Iw)⁻¹ hu_mem
    rwa [smul_smul, inv_mul_cancel₀ huIw_ne, one_smul] at h
  let T_k : Finset (Fin g) := Finset.univ.filter fun p : Fin g ↦ p.1 < k
  have hTk_card : T_k.card = k := by
    have heq : T_k = Finset.univ.image (fun r : Fin k ↦ (⟨r.1, by omega⟩ : Fin g)) := by
      ext p; simp only [T_k, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h ↦ ⟨⟨p.1, h⟩, rfl⟩, fun ⟨r, hr⟩ ↦ by rw [← hr]; exact r.2⟩
    rw [heq, Finset.card_image_of_injective _ (fun a b h ↦ Fin.ext (Fin.mk.inj h)),
      Finset.card_univ, Fintype.card_fin]
  have heq_card : Fintype.card S_w = Fintype.card T_k := by simp [hSw_card, hTk_card]
  have heq_compl : Fintype.card (Finset.univ \ S_w : Finset (Fin g)) =
      Fintype.card (Finset.univ \ T_k : Finset (Fin g)) := by
    simp [hSw_card, hTk_card]
  let e1 : S_w ≃ T_k := Fintype.equivOfCardEq heq_card
  let e2 : (Finset.univ \ S_w : Finset (Fin g)) ≃ (Finset.univ \ T_k : Finset (Fin g)) :=
    Fintype.equivOfCardEq heq_compl
  let π : Equiv.Perm (Fin g) :=
    { toFun := fun p ↦ if h : p ∈ S_w then (e1 ⟨p, h⟩).1
        else (e2 ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, h⟩⟩).1
      invFun := fun q ↦ if h : q ∈ T_k then (e1.symm ⟨q, h⟩).1
        else (e2.symm ⟨q, Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, h⟩⟩).1
      left_inv := fun p ↦ by
        by_cases h : p ∈ S_w
        · simp [h, (e1 ⟨p, h⟩).2]
        · have hnot : (e2 ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ p, h⟩⟩).1 ∉ T_k :=
            (Finset.mem_sdiff.mp (e2 ⟨p, _⟩).2).2
          simp [h, hnot]
      right_inv := fun q ↦ by
        by_cases h : q ∈ T_k
        · simp [h, (e1.symm ⟨q, h⟩).2]
        · have hnot :
              (e2.symm ⟨q, Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, h⟩⟩).1 ∉ S_w :=
            (Finset.mem_sdiff.mp (e2.symm ⟨q, _⟩).2).2
          simp [h, hnot] }
  have hpi_img : S_w.image π = T_k := by
    ext q
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨p, hp, rfl⟩; simp [π, hp, (e1 ⟨p, hp⟩).2]
    · intro hq
      exact ⟨(e1.symm ⟨q, hq⟩).1, (e1.symm ⟨q, hq⟩).2,
        by simp [π, (e1.symm ⟨q, hq⟩).2]⟩
  have hmem := hU_inv (sympPermMat g π) (isSympMat_sympPermMat g π) _ hIw_mem
  rw [sympPermMat_def] at hmem
  obtain ⟨s, hs, hval⟩ := wedgeOp_signedPermMat_apply_basis g k _ (fun _ ↦ 1) Iw
  rw [hval, Finset.prod_const_one, mul_one] at hmem
  have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hs; norm_num at hs
  have hidx_eq : (⟨Iw.1.image (sympPerm g π), by
      rw [Finset.card_image_of_injective _ (sympPerm g π).injective]
      exact Iw.2⟩ : WedgeIdx g k) = topWedgeIdx g k hkg := by
    apply Subtype.ext; ext x
    simp only [Finset.mem_image, Iw, mem_topWedgeIdx_iff]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      rw [sympPerm_apply_lt g π p.2]
      have hmemTk : π p ∈ T_k := hpi_img ▸ Finset.mem_image_of_mem π hp
      simpa [T_k] using hmemTk
    · intro hx
      have hmemTk : (⟨x.1, lt_of_lt_of_le hx hkg⟩ : Fin g) ∈ T_k := by simp [T_k, hx]
      rw [← hpi_img, Finset.mem_image] at hmemTk
      obtain ⟨p, hp, hpp⟩ := hmemTk
      refine ⟨⟨p.1, by omega⟩, ⟨p, hp, rfl⟩, ?_⟩
      rw [sympPerm_apply_lt g π p.2]
      exact Fin.ext (congrArg (fun r : Fin g ↦ r.1) hpp)
  rw [hidx_eq] at hmem
  simpa [smul_smul, inv_mul_cancel₀ hs0] using U.smul_mem s⁻¹ hmem

/-! ### 3. Main Irreducibility Theorem -/

/-- **Irreducibility of Fundamental Representations**: for `1 ≤ k ≤ g`, `wedgeFund g k` has no
proper nonzero `Sp(2g, ℝ)`-invariant subspace. -/
theorem wedgeFund_irreducible {g k : ℕ} (hk1 : 1 ≤ k) (hkg : k ≤ g)
    {U : Submodule ℝ (WedgeSpace g k)} (hU_le : U ≤ wedgeFund g k hkg) (hU_ne : U ≠ ⊥)
    (hU_inv : ∀ A, IsSympMat g A → ∀ u ∈ U, wedgeOp g k A u ∈ U) :
    U = wedgeFund g k hkg := by
  suffices htop : wedgeBasis g k (topWedgeIdx g k hkg) ∈ U by
    refine le_antisymm hU_le ?_
    rw [wedgeFund_def, Submodule.span_le]
    rintro _ ⟨A, hA, rfl⟩
    exact hU_inv A hA _ htop
  let P : ℕ → Prop := fun m ↦
    ∃ (w : Fin g → ℤ) (u : WedgeSpace g k),
      (∀ p, w p = 1 ∨ w p = 0 ∨ w p = -1) ∧
      u ∈ U ∧ u ≠ 0 ∧ (∀ I, u I ≠ 0 → idxWeight I = w) ∧
      (Finset.univ.filter fun p : Fin g ↦ w p ≠ 0).card = m
  have hP_ex : ∃ m, P m := by
    have hex_u : ∃ u ∈ U, u ≠ 0 := by
      by_contra hall; push Not at hall
      exact hU_ne (eq_bot_iff.mpr fun u hu ↦ by simp [hall u hu])
    obtain ⟨u0, hu0_mem, hu0_ne⟩ := hex_u
    have hex_I : ∃ I : WedgeIdx g k, u0 I ≠ 0 := by
      by_contra hall; push Not at hall
      exact hu0_ne (by ext I; exact hall I)
    obtain ⟨I0, hI0⟩ := hex_I
    let w0 := idxWeight I0
    have hw0 : ∀ p, w0 p = 1 ∨ w0 p = 0 ∨ w0 p = -1 := fun p ↦ idxWeight_cases I0 p
    refine ⟨_, w0, weightProj g k w0 u0, hw0, weightProj_mem hU_inv w0 hu0_mem, ?_, ?_, rfl⟩
    · intro h0
      have := congrArg (fun z : WedgeSpace g k ↦ z I0) h0
      simp only [weightProj_coord hw0, w0, ↓reduceIte] at this
      exact hI0 this
    · intro I hI
      rw [weightProj_coord hw0] at hI
      by_contra hne
      simp only [hne, ↓reduceIte] at hI
      exact hI rfl
  have hP_bdd : ∀ m, P m → m ≤ k := by
    rintro m ⟨w, u, _, _, hu_ne, hu_supp, rfl⟩
    have hex_I : ∃ I : WedgeIdx g k, u I ≠ 0 := by
      by_contra hall; push Not at hall; exact hu_ne (by ext I; exact hall I)
    obtain ⟨I, hI⟩ := hex_I
    have hwI := hu_supp I hI
    have hcard_le : (Finset.univ.filter fun p : Fin g ↦ w p ≠ 0).card ≤ I.1.card := by
      let f : Fin g → Fin (2 * g) := fun p ↦
        if (⟨p.1, by omega⟩ : Fin (2 * g)) ∈ I.1 then ⟨p.1, by omega⟩
        else (⟨p.1, by omega⟩ : Fin (2 * g)).rev
      have hf_inj : Set.InjOn f ↑(Finset.univ.filter fun p : Fin g ↦ w p ≠ 0) := by
        intro p₁ _ p₂ _ heq
        dsimp only [f] at heq
        split_ifs at heq with h1 h2 h2
        · exact Fin.ext (Fin.mk.inj heq)
        · have := congrArg Fin.val heq; simp [Fin.val_rev] at this; omega
        · have := congrArg Fin.val heq; simp [Fin.val_rev] at this; omega
        · have hrev : (⟨p₁.1, by omega⟩ : Fin (2 * g)) = ⟨p₂.1, by omega⟩ := by
            rw [← Fin.rev_rev ⟨p₁.1, by omega⟩, ← Fin.rev_rev ⟨p₂.1, by omega⟩, heq]
          exact Fin.ext (Fin.mk.inj hrev)
      have hf_mem : ∀ p ∈ Finset.univ.filter (fun p : Fin g ↦ w p ≠ 0), f p ∈ I.1 := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [← hwI, idxWeight_def] at hp
        dsimp only [f]
        split_ifs with h1
        · exact h1
        · by_contra h2; simp [h1, h2] at hp
      calc (Finset.univ.filter fun p : Fin g ↦ w p ≠ 0).card
          = ((Finset.univ.filter fun p : Fin g ↦ w p ≠ 0).image f).card :=
            (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ I.1.card := Finset.card_le_card (Finset.image_subset_iff.mpr hf_mem)
    rwa [I.2] at hcard_le
  classical
  let mSet : Finset ℕ := (Finset.range (k + 1)).filter P
  have hmSet_ne : mSet.Nonempty := by
    obtain ⟨m0, hm0⟩ := hP_ex
    exact ⟨m0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hP_bdd m0 hm0)), hm0⟩⟩
  let m := mSet.max' hmSet_ne
  have hm_P : P m := (Finset.mem_filter.mp (Finset.max'_mem mSet hmSet_ne)).2
  have hm_max : ∀ m', P m' → m' ≤ m := fun m' hm' ↦
    Finset.le_max' mSet m'
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hP_bdd m' hm')), hm'⟩)
  obtain ⟨w0, u0, hw0, hu0, hu0_ne, hu0_supp, hw0_card⟩ := hm_P
  obtain ⟨w, u, hw, hu_mem, hu_ne, hu_supp, hw_card⟩ :=
    exists_nonneg_weight_mem hU_inv hw0 hu0 hu0_ne hu0_supp hw0_card
  have hm_eq_k : m = k := by
    by_contra hne_mk
    have hm_lt_k : m < k := lt_of_le_of_ne (hP_bdd m ⟨w, u, fun p ↦ by
      rcases hw p with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h),
      hu_mem, hu_ne, hu_supp, hw_card⟩) hne_mk
    have hex_Istar : ∃ I : WedgeIdx g k, u I ≠ 0 := by
      by_contra hall; push Not at hall; exact hu_ne (by ext I; exact hall I)
    obtain ⟨Istar, hIstar⟩ := hex_Istar
    have hw_Istar : idxWeight Istar = w := hu_supp Istar hIstar
    have hex_pair : ∃ p0 : Fin g, (⟨p0.1, by omega⟩ : Fin (2 * g)) ∈ Istar.1 ∧
        (⟨p0.1, by omega⟩ : Fin (2 * g)).rev ∈ Istar.1 := by
      by_contra hall
      push Not at hall
      have hsub : Istar.1 ⊆ (Finset.univ.filter fun p : Fin g ↦ w p ≠ 0).image
          (fun p : Fin g ↦ (⟨p.1, by omega⟩ : Fin (2 * g))) := by
        intro x hx
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hxg : x.1 < g
        · refine ⟨⟨x.1, hxg⟩, ?_, Fin.ext rfl⟩
          have hnr : (⟨x.1, by omega⟩ : Fin (2 * g)).rev ∉ Istar.1 := hall ⟨x.1, hxg⟩ hx
          rw [← hw_Istar, idxWeight_def]; simp [hx, hnr]
        · exfalso
          let p : Fin g := ⟨x.rev.1, by simp [Fin.val_rev]; omega⟩
          have hxr : x = (⟨p.1, by omega⟩ : Fin (2 * g)).rev := by
            ext; simp only [p, Fin.val_rev]; have := x.2; omega
          have hwp : w p = idxWeight Istar p := (congrFun hw_Istar p).symm
          rw [idxWeight_def] at hwp
          have h1 : (⟨p.1, by omega⟩ : Fin (2 * g)).rev ∈ Istar.1 := hxr ▸ hx
          rcases hw p with h | h
          · simp only [h, h1, ↓reduceIte] at hwp; split_ifs at hwp <;> omega
          · simp only [h, h1, ↓reduceIte] at hwp
            by_cases h0 : (⟨p.1, by omega⟩ : Fin (2 * g)) ∈ Istar.1
            · exact hall p h0 h1
            · simp [h0] at hwp
      have hle : k ≤ m := by
        calc k = Istar.1.card := Istar.2.symm
          _ ≤ ((Finset.univ.filter fun p : Fin g ↦ w p ≠ 0).image _).card :=
              Finset.card_le_card hsub
          _ ≤ (Finset.univ.filter fun p : Fin g ↦ w p ≠ 0).card := Finset.card_image_le
          _ = m := hw_card
      omega
    obtain ⟨p0, hp0_in, hp0_rev_in⟩ := hex_pair
    have hk2 : 2 ≤ k := by
      have hsub : ({(⟨p0.1, by omega⟩ : Fin (2 * g)),
          (⟨p0.1, by omega⟩ : Fin (2 * g)).rev} : Finset (Fin (2 * g))) ⊆ Istar.1 := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hp0_in
        · exact hp0_rev_in
      have hne : (⟨p0.1, by omega⟩ : Fin (2 * g)) ≠
          (⟨p0.1, by omega⟩ : Fin (2 * g)).rev := by
        intro h; have := congrArg Fin.val h; simp [Fin.val_rev] at this; omega
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair hne, Istar.2] at hcard
      exact hcard
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    have hPm2 : P (m + 2) := exists_higher_weight_of_pair hkg hU_le hU_inv hu_mem hu_supp
      hw_card hIstar hp0_in hp0_rev_in
    have hle := hm_max (m + 2) hPm2
    omega
  rw [hm_eq_k] at hw_card
  exact topWedgeBasis_mem_of_max_weight hkg hU_inv hw hu_mem hu_ne hu_supp hw_card

end Irreducibility

end Dynamics
