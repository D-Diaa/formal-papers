module

public import PaperLib.Combinatorics.AlternatingSignMatrix.CrossYangBaxter
public import PaperLib.Combinatorics.AlternatingSignMatrix.SixVertexLattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Horizontal and Vertical Train Arguments for the Six-Vertex Model

This module establishes the row-transposition and column-transposition **train arguments** for
Yang-Baxter integrable six-vertex lattice models on arbitrary `n × m` rectangular grids, following
Baxter (*Exactly Solved Models in Statistical Mechanics*, 1982) and Brubaker, Bump, and Friedberg
(*Schur polynomials and the Yang-Baxter equation*, *Comm. Math. Phys.* 308 (2011), 281–301).

## Main declarations

* `Combinatorics.SixVertex.horizontal_train_argument`: propagating a horizontal cross vertex
  across all `m` columns of an `n × m` lattice swaps adjacent row spectral parameters `I r₀` and
  `I r₁` while summing over boundary states at `(r₀, r₁)`.
* `Combinatorics.SixVertex.horizontal_train_argument_emptyLeft`: specialization of
  `horizontal_train_argument` when the left boundary entries `bc.left r₀` and `bc.left r₁` are
  both `false`.
* `Combinatorics.SixVertex.vertical_train_argument`: propagating a vertical cross vertex across all
  `n` rows of an `n × m` lattice swaps adjacent column spectral parameters `J c₀` and `J c₁` while
  summing over boundary states at `(c₀, c₁)`.
* `Combinatorics.SixVertex.vertical_train_argument_emptyBottom`: specialization of
  `vertical_train_argument` when the bottom boundary entries `bc.bottom c₀` and `bc.bottom c₁`
  are both `false`.
-/

@[expose] public section

namespace Combinatorics.SixVertex

/-! ### Unconstrained Edge-Sum Representation of the Partition Function -/

@[ext]
private structure EdgeArrays (n m : ℕ) (bc : BoundaryCondition n m) where
  horiz : Fin n → Fin (m + 1) → Bool
  vert : Fin (n + 1) → Fin m → Bool
  left_eq : ∀ r, horiz r 0 = bc.left r
  right_eq : ∀ r, horiz r (Fin.last m) = bc.right r
  top_eq : ∀ c, vert 0 c = bc.top c
  bottom_eq : ∀ c, vert (Fin.last n) c = bc.bottom c

private def EdgeArrays.equivSubtype (n m : ℕ) (bc : BoundaryCondition n m) :
    EdgeArrays n m bc ≃
      { p : (Fin n → Fin (m + 1) → Bool) × (Fin (n + 1) → Fin m → Bool) //
        (∀ r, p.1 r 0 = bc.left r) ∧
        (∀ r, p.1 r (Fin.last m) = bc.right r) ∧
        (∀ c, p.2 0 c = bc.top c) ∧
        (∀ c, p.2 (Fin.last n) c = bc.bottom c) } where
  toFun e := ⟨(e.horiz, e.vert), e.left_eq, e.right_eq, e.top_eq, e.bottom_eq⟩
  invFun p :=
    { horiz := p.1.1
      vert := p.1.2
      left_eq := p.2.1
      right_eq := p.2.2.1
      top_eq := p.2.2.2.1
      bottom_eq := p.2.2.2.2 }
  left_inv e := by cases e; rfl
  right_inv p := by rcases p with ⟨⟨h, v⟩, hp⟩; rfl

private instance instFintypeEdgeArrays (n m : ℕ) (bc : BoundaryCondition n m) :
    Fintype (EdgeArrays n m bc) :=
  Fintype.ofEquiv _ (EdgeArrays.equivSubtype n m bc).symm

private def EdgeArrays.weightOpt {α : Type*} {β : Type*} {R : Type*} [CommSemiring R]
    {n m : ℕ} {bc : BoundaryCondition n m}
    (e : EdgeArrays n m bc) (W : Weights α β R) (I : Fin n → α) (J : Fin m → β) : R :=
  ∏ r : Fin n, ∏ c : Fin m,
    W.evalOpt (I r) (J c)
      (e.horiz r c.castSucc) (e.vert r.castSucc c) (e.horiz r c.succ) (e.vert r.succ c)

private theorem partitionFunction_eq_sum_edgeArrays {α : Type*} {β : Type*} {R : Type*}
    [CommSemiring R] {n m : ℕ} (W : Weights α β R) (I : Fin n → α) (J : Fin m → β)
    (bc : BoundaryCondition n m) :
    partitionFunction W I J bc = ∑ e : EdgeArrays n m bc, e.weightOpt W I J := by
  classical
  let P : EdgeArrays n m bc → Prop := fun e ↦
    ∀ (r : Fin n) (c : Fin m),
      (e.horiz r c.castSucc).toNat + (e.vert r.castSucc c).toNat =
        (e.horiz r c.succ).toNat + (e.vert r.succ c).toNat
  let eqv : AdmissibleState n m bc ≃ { e : EdgeArrays n m bc // P e } :=
    { toFun := fun s ↦
        ⟨{ horiz := s.horiz, vert := s.vert, left_eq := s.left_eq, right_eq := s.right_eq,
           top_eq := s.top_eq, bottom_eq := s.bottom_eq }, s.conserved⟩
      invFun := fun e ↦
        { horiz := e.1.horiz, vert := e.1.vert, left_eq := e.1.left_eq, right_eq := e.1.right_eq,
          top_eq := e.1.top_eq, bottom_eq := e.1.bottom_eq, conserved := e.2 }
      left_inv := fun s ↦ by cases s; rfl
      right_inv := fun e ↦ by cases e; rfl }
  rw [partitionFunction_def, ← eqv.symm.sum_comp]
  have hcongr : ∀ x : { e : EdgeArrays n m bc // P e },
      (eqv.symm x).weight W I J = x.1.weightOpt W I J := by
    rintro ⟨e, hp⟩
    rw [AdmissibleState.weight_def]
    unfold EdgeArrays.weightOpt
    refine Finset.prod_congr rfl fun r _ ↦ Finset.prod_congr rfl fun c _ ↦ ?_
    exact (W.evalOpt_of_conserved (I r) (J c) (hp r c)).symm
  simp_rw [hcongr]
  let eqvSub :
      { e : EdgeArrays n m bc // P e } ≃ { e : EdgeArrays n m bc // e ∈ Finset.univ.filter P } :=
    Equiv.subtypeEquivRight fun _ ↦
      (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))).symm
  rw [← eqvSub.symm.sum_comp]
  change (∑ i : Finset.univ.filter P, (i : EdgeArrays n m bc).weightOpt W I J) = _
  rw [Finset.sum_coe_sort (Finset.univ.filter P) (fun e ↦ e.weightOpt W I J), Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  split_ifs with hp
  · rfl
  · simp only [not_forall] at hp
    rcases hp with ⟨r₀, c₀, hbad⟩
    symm
    unfold EdgeArrays.weightOpt
    refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
    refine Finset.prod_eq_zero (Finset.mem_univ c₀) ?_
    exact W.evalOpt_eq_zero_of_not_conserved (I r₀) (J c₀) hbad

/-! ### Horizontal Train Argument -/

@[ext]
private structure ColVerts (n : ℕ) (t b : Bool) where
  vert : Fin (n + 1) → Bool
  top_eq : vert 0 = t
  bottom_eq : vert (Fin.last n) = b

private def ColVerts.equivSubtype (n : ℕ) (t b : Bool) :
    ColVerts n t b ≃ { v : Fin (n + 1) → Bool // v 0 = t ∧ v (Fin.last n) = b } where
  toFun v := ⟨v.vert, v.top_eq, v.bottom_eq⟩
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv v := by cases v; rfl
  right_inv p := by rcases p with ⟨v, hv⟩; rfl

private instance instFintypeColVerts (n : ℕ) (t b : Bool) : Fintype (ColVerts n t b) :=
  Fintype.ofEquiv _ (ColVerts.equivSubtype n t b).symm

private def colWeightOpt {α : Type*} {β : Type*} {R : Type*} [CommSemiring R]
    {n : ℕ} (W : Weights α β R) (I : Fin n → α) (y : β)
    (l r : Fin n → Bool) {t b : Bool} (v : ColVerts n t b) : R :=
  ∏ row : Fin n, W.evalOpt (I row) y (l row) (v.vert row.castSucc) (r row) (v.vert row.succ)

private def restrictCols {n m : ℕ} (bc : BoundaryCondition n (m + 1)) (mid : Fin n → Bool) :
    BoundaryCondition n m where
  left := bc.left
  right := mid
  top c := bc.top c.castSucc
  bottom c := bc.bottom c.castSucc

private def edgeArraysSuccEquiv {n m : ℕ} (bc : BoundaryCondition n (m + 1)) :
    EdgeArrays n (m + 1) bc ≃
      Σ mid : Fin n → Bool,
        EdgeArrays n m (restrictCols bc mid) ×
          ColVerts n (bc.top (Fin.last m)) (bc.bottom (Fin.last m)) where
  toFun e :=
    ⟨fun r ↦ e.horiz r (Fin.castSucc (Fin.last m)),
      { horiz := fun r k ↦ e.horiz r k.castSucc
        vert := fun k c ↦ e.vert k c.castSucc
        left_eq := fun r ↦ e.left_eq r
        right_eq := fun _ ↦ rfl
        top_eq := fun c ↦ e.top_eq c.castSucc
        bottom_eq := fun c ↦ e.bottom_eq c.castSucc },
      { vert := fun k ↦ e.vert k (Fin.last m)
        top_eq := e.top_eq (Fin.last m)
        bottom_eq := e.bottom_eq (Fin.last m) }⟩
  invFun p :=
    { horiz := fun r ↦ Fin.lastCases (bc.right r) (p.2.1.horiz r)
      vert := fun k ↦ Fin.lastCases (p.2.2.vert k) (p.2.1.vert k)
      left_eq := fun r ↦ by
        change Fin.lastCases (bc.right r) (p.2.1.horiz r) (Fin.castSucc 0) = bc.left r
        rw [Fin.lastCases_castSucc]
        exact p.2.1.left_eq r
      right_eq := fun r ↦ Fin.lastCases_last
      top_eq := fun c ↦ by
        refine Fin.lastCases ?_ (fun c' ↦ ?_) c
        · rw [Fin.lastCases_last]; exact p.2.2.top_eq
        · rw [Fin.lastCases_castSucc]; exact p.2.1.top_eq c'
      bottom_eq := fun c ↦ by
        refine Fin.lastCases ?_ (fun c' ↦ ?_) c
        · rw [Fin.lastCases_last]; exact p.2.2.bottom_eq
        · rw [Fin.lastCases_castSucc]; exact p.2.1.bottom_eq c' }
  left_inv e := by
    ext r k
    · refine Fin.lastCases ?_ (fun k' ↦ ?_) k
      · simp [e.right_eq r]
      · simp
    · refine Fin.lastCases ?_ (fun c' ↦ ?_) k <;> simp
  right_inv p := by
    rcases p with ⟨mid, ⟨hL, vL, hlL, hrL, htL, hbL⟩, ⟨vR, htR, hbR⟩⟩
    have hmid : (fun r ↦ Fin.lastCases (bc.right r) (hL r) (Fin.last m).castSucc) = mid :=
      funext fun r ↦ (Fin.lastCases_castSucc (Fin.last m)).trans (hrL r)
    subst hmid
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
    · ext r k <;> simp
    · ext k; simp

private theorem edgeArraysSucc_weightOpt {α : Type*} {β : Type*} {R : Type*} [CommSemiring R]
    {n m : ℕ} (W : Weights α β R) (I : Fin n → α) (J : Fin (m + 1) → β)
    (bc : BoundaryCondition n (m + 1)) (mid : Fin n → Bool)
    (eL : EdgeArrays n m (restrictCols bc mid))
    (vR : ColVerts n (bc.top (Fin.last m)) (bc.bottom (Fin.last m))) :
    ((edgeArraysSuccEquiv bc).symm ⟨mid, eL, vR⟩).weightOpt W I J =
      eL.weightOpt W I (fun c ↦ J c.castSucc) *
        colWeightOpt W I (J (Fin.last m)) mid bc.right vR := by
  unfold EdgeArrays.weightOpt colWeightOpt
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun c _ ↦ ?_
    have hcs : c.castSucc.succ = c.succ.castSucc := rfl
    change W.evalOpt (I r) (J c.castSucc)
      (Fin.lastCases (bc.right r) (eL.horiz r) c.castSucc.castSucc)
      (Fin.lastCases (vR.vert r.castSucc) (eL.vert r.castSucc) c.castSucc)
      (Fin.lastCases (bc.right r) (eL.horiz r) c.castSucc.succ)
      (Fin.lastCases (vR.vert r.succ) (eL.vert r.succ) c.castSucc) = _
    rw [hcs, Fin.lastCases_castSucc, Fin.lastCases_castSucc, Fin.lastCases_castSucc,
      Fin.lastCases_castSucc]
  · change W.evalOpt (I r) (J (Fin.last m))
      (Fin.lastCases (bc.right r) (eL.horiz r) (Fin.last m).castSucc)
      (Fin.lastCases (vR.vert r.castSucc) (eL.vert r.castSucc) (Fin.last m))
      (Fin.lastCases (bc.right r) (eL.horiz r) (Fin.last (m + 1)))
      (Fin.lastCases (vR.vert r.succ) (eL.vert r.succ) (Fin.last m)) = _
    rw [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.lastCases_last, Fin.lastCases_last,
      eL.right_eq r]
    rfl

private theorem partitionFunction_zero_cols {α : Type*} {β : Type*} {R : Type*} [CommSemiring R]
    {n : ℕ} (W : Weights α β R) (I : Fin n → α) (J : Fin 0 → β)
    (bc : BoundaryCondition n 0) :
    partitionFunction W I J bc = if bc.left = bc.right then 1 else 0 := by
  classical
  split_ifs with hlr
  · let e₀ : EdgeArrays n 0 bc :=
      { horiz := fun r _ ↦ bc.left r
        vert := fun _ c ↦ Fin.elim0 c
        left_eq := fun _ ↦ rfl
        right_eq := fun r ↦ congrFun hlr r
        top_eq := fun c ↦ Fin.elim0 c
        bottom_eq := fun c ↦ Fin.elim0 c }
    have hunique : ∀ e : EdgeArrays n 0 bc, e = e₀ := by
      intro e; ext r k
      · fin_cases k; exact e.left_eq r
      · exact Fin.elim0 k
    let : Unique (EdgeArrays n 0 bc) := { default := e₀, uniq := hunique }
    rw [partitionFunction_eq_sum_edgeArrays, Fintype.sum_unique]
    simp [EdgeArrays.weightOpt]
  · rw [partitionFunction_eq_sum_edgeArrays, Finset.sum_eq_zero]
    intro e _
    exfalso; apply hlr; ext r
    calc bc.left r = e.horiz r 0 := (e.left_eq r).symm
      _ = e.horiz r (Fin.last 0) := rfl
      _ = bc.right r := e.right_eq r

private theorem partitionFunction_succ_cols {α : Type*} {β : Type*} {R : Type*} [CommSemiring R]
    {n m : ℕ} (W : Weights α β R) (I : Fin n → α) (J : Fin (m + 1) → β)
    (bc : BoundaryCondition n (m + 1)) :
    partitionFunction W I J bc =
      ∑ mid : Fin n → Bool,
        partitionFunction W I (fun c ↦ J c.castSucc) (restrictCols bc mid) *
          ∑ v : ColVerts n (bc.top (Fin.last m)) (bc.bottom (Fin.last m)),
            colWeightOpt W I (J (Fin.last m)) mid bc.right v := by
  rw [partitionFunction_eq_sum_edgeArrays]
  have hrew :
      (∑ e : EdgeArrays n (m + 1) bc, e.weightOpt W I J) =
      ∑ e : EdgeArrays n (m + 1) bc,
        ((edgeArraysSuccEquiv bc).symm (edgeArraysSuccEquiv bc e)).weightOpt W I J :=
    Finset.sum_congr rfl fun e _ ↦ by rw [(edgeArraysSuccEquiv bc).symm_apply_apply e]
  rw [hrew, (edgeArraysSuccEquiv bc).sum_comp
    (fun p ↦ ((edgeArraysSuccEquiv bc).symm p).weightOpt W I J)]
  have hsig := Fintype.sum_sigma
    (fun p : Σ mid : Fin n → Bool,
      EdgeArrays n m (restrictCols bc mid) ×
        ColVerts n (bc.top (Fin.last m)) (bc.bottom (Fin.last m)) ↦
      ((edgeArraysSuccEquiv bc).symm p).weightOpt W I J)
  rw [hsig]
  refine Finset.sum_congr rfl fun mid _ ↦ ?_
  rw [partitionFunction_eq_sum_edgeArrays, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun eL _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun vR _ ↦ edgeArraysSucc_weightOpt W I J bc mid eL vR

private theorem colWeightOpt_step {α : Type*} {β : Type*} {R : Type*} [CommSemiring R]
    {n : ℕ} (W : Weights α β R) (WH : HCrossWeights α R)
    (hyb : HorizontalYangBaxter W WH) (I : Fin n → α) (y : β)
    {i : ℕ} (hi : i + 1 < n) (mid r : Fin n → Bool) (t b : Bool) :
    let r₀ : Fin n := ⟨i, by omega⟩
    let r₁ : Fin n := ⟨i + 1, hi⟩
    ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ v : ColVerts n t b,
      WH.evalOpt (I r₁) (I r₀) (mid r₀) (mid r₁) b₀ b₁ *
        colWeightOpt W (swapRows r₀ r₁ I) y (setTwoRows mid r₀ r₁ b₀ b₁) r v =
    ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ v : ColVerts n t b,
      colWeightOpt W I y mid (setTwoRows r r₀ r₁ b₀ b₁) v *
        WH.evalOpt (I r₁) (I r₀) b₀ b₁ (r r₀) (r r₁) := by
  intro r₀ r₁
  have hrne : r₀ ≠ r₁ := by simp [r₀, r₁, Fin.ext_iff]
  let idx : Fin (n + 1) := r₁.castSucc
  have hidx0 : idx ≠ 0 := by simp [idx, r₁, Fin.ext_iff]
  have hidxlast : idx ≠ Fin.last n := by simp [idx, r₁, Fin.ext_iff]; omega
  let updV : ColVerts n t b → Bool → ColVerts n t b := fun v k ↦
    { vert := Function.update v.vert idx k
      top_eq := by rw [Function.update_of_ne hidx0.symm]; exact v.top_eq
      bottom_eq := by rw [Function.update_of_ne hidxlast.symm]; exact v.bottom_eq }
  have hupd_apply : ∀ (v : ColVerts n t b) (k : Bool), (updV v k).vert idx = k := fun _ _ ↦ by
    simp [updV]
  have hupd_upd : ∀ (v : ColVerts n t b) (k₁ k₂ : Bool), updV (updV v k₁) k₂ = updV v k₂ := by
    intro v k₁ k₂; ext m; simp [updV]
  have hupd_self : ∀ v : ColVerts n t b, updV v (v.vert idx) = v := by
    intro v; ext m; simp [updV]
  let V0 := { v : ColVerts n t b // v.vert idx = false }
  let veqv : ColVerts n t b ≃ V0 × Bool :=
    { toFun := fun v ↦ (⟨updV v false, hupd_apply v false⟩, v.vert idx)
      invFun := fun p ↦ updV p.1.1 p.2
      left_inv := fun v ↦ by simp [hupd_upd, hupd_self]
      right_inv := fun p ↦ by
        rcases p with ⟨⟨v, hv0⟩, k⟩
        ext m
        · simp only [updV]
          by_cases hm : m = idx
          · subst hm; simp [hv0]
          · simp [hm]
        · exact hupd_apply v k }
  have hprod_split : ∀ (f : Fin n → R),
      ∏ row : Fin n, f row =
        (f r₀ * f r₁) * ∏ row ∈ (Finset.univ.erase r₁).erase r₀, f row := by
    intro f
    have hr0_mem : r₀ ∈ Finset.univ.erase r₁ := Finset.mem_erase.mpr ⟨hrne, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ r₁),
      ← Finset.mul_prod_erase (Finset.univ.erase r₁) f hr0_mem]
    ring
  have hother : ∀ (b₀ b₁ : Bool) (v₀ : V0) (k : Bool),
      ∏ row ∈ (Finset.univ.erase r₁).erase r₀,
        W.evalOpt (swapRows r₀ r₁ I row) y
          (setTwoRows mid r₀ r₁ b₀ b₁ row) ((updV v₀.1 k).vert row.castSucc)
          (r row) ((updV v₀.1 k).vert row.succ) =
      ∏ row ∈ (Finset.univ.erase r₁).erase r₀,
        W.evalOpt (I row) y (mid row) ((updV v₀.1 k).vert row.castSucc)
          (r row) ((updV v₀.1 k).vert row.succ) := by
    intro b₀ b₁ v₀ k
    refine Finset.prod_congr rfl fun row hrow ↦ ?_
    have h0 : row ≠ r₀ := (Finset.mem_erase.mp hrow).1
    have h1 : row ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hrow).2).1
    have hswap : swapRows r₀ r₁ I row = I row := by
      simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
    rw [hswap]
    simp [h0, h1]
  have hother_k : ∀ (v₀ : V0) (k : Bool),
      ∏ row ∈ (Finset.univ.erase r₁).erase r₀,
        W.evalOpt (I row) y (mid row) ((updV v₀.1 k).vert row.castSucc)
          (r row) ((updV v₀.1 k).vert row.succ) =
      ∏ row ∈ (Finset.univ.erase r₁).erase r₀,
        W.evalOpt (I row) y (mid row) (v₀.1.vert row.castSucc)
          (r row) (v₀.1.vert row.succ) := by
    intro v₀ k
    refine Finset.prod_congr rfl fun row hrow ↦ ?_
    have h0 : row ≠ r₀ := (Finset.mem_erase.mp hrow).1
    have h1 : row ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hrow).2).1
    have hv1 : (updV v₀.1 k).vert row.castSucc = v₀.1.vert row.castSucc := by
      have hne1 : row.castSucc ≠ idx := fun h ↦ h1 (Fin.castSucc_inj.mp h)
      simp [updV, hne1]
    have hv2 : (updV v₀.1 k).vert row.succ = v₀.1.vert row.succ := by
      have hne2 : row.succ ≠ idx := by
        intro h; apply h0; ext
        have hval := congrArg Fin.val h
        simp only [idx, r₁, r₀, Fin.val_succ, Fin.val_castSucc] at hval ⊢
        omega
      simp [updV, hne2]
    rw [hv1, hv2]
  have hr0_swap : swapRows r₀ r₁ I r₀ = I r₁ := by simp
  have hr1_swap : swapRows r₀ r₁ I r₁ = I r₀ := by simp
  have hr0_succ : r₀.succ = idx := by ext; simp [r₀, r₁, idx]
  have hr0_cast : ∀ (v₀ : V0) (k : Bool),
      (updV v₀.1 k).vert r₀.castSucc = v₀.1.vert r₀.castSucc := fun v₀ k ↦ by
    have hne : r₀.castSucc ≠ idx := by simp [r₀, r₁, idx, Fin.ext_iff]
    simp [updV, hne]
  have hr1_succ : ∀ (v₀ : V0) (k : Bool),
      (updV v₀.1 k).vert r₁.succ = v₀.1.vert r₁.succ := fun v₀ k ↦ by
    have hne : r₁.succ ≠ idx := by simp [r₁, idx, Fin.ext_iff]
    simp [updV, hne]
  have hset_r0 : ∀ (g : Fin n → Bool) (b₀ b₁ : Bool), setTwoRows g r₀ r₁ b₀ b₁ r₀ = b₀ :=
    fun g b₀ b₁ ↦ by simp [Function.update_of_ne hrne]
  have hset_r1 : ∀ (g : Fin n → Bool) (b₀ b₁ : Bool), setTwoRows g r₀ r₁ b₀ b₁ r₁ = b₁ :=
    fun g b₀ b₁ ↦ by simp
  simp_rw [← veqv.symm.sum_comp, Fintype.sum_prod_type]
  have hcomm : ∀ f : Bool → Bool → V0 → Bool → R,
      (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ v₀ : V0, ∑ k : Bool, f b₀ b₁ v₀ k) =
      ∑ v₀ : V0, ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ k : Bool, f b₀ b₁ v₀ k := by
    intro f
    calc (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ v₀ : V0, ∑ k : Bool, f b₀ b₁ v₀ k)
        = ∑ b₁ : Bool, ∑ b₀ : Bool, ∑ v₀ : V0, ∑ k : Bool, f b₀ b₁ v₀ k := Finset.sum_comm
      _ = ∑ b₁ : Bool, ∑ v₀ : V0, ∑ b₀ : Bool, ∑ k : Bool, f b₀ b₁ v₀ k :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ v₀ : V0, ∑ b₁ : Bool, ∑ b₀ : Bool, ∑ k : Bool, f b₀ b₁ v₀ k := Finset.sum_comm
      _ = ∑ v₀ : V0, ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ k : Bool, f b₀ b₁ v₀ k :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hcomm, hcomm]
  refine Finset.sum_congr rfl fun v₀ _ ↦ ?_
  let rest := ∏ row ∈ (Finset.univ.erase r₁).erase r₀,
    W.evalOpt (I row) y (mid row) (v₀.1.vert row.castSucc) (r row) (v₀.1.vert row.succ)
  have htermL : ∀ b₀ b₁ k : Bool,
      WH.evalOpt (I r₁) (I r₀) (mid r₀) (mid r₁) b₀ b₁ *
        colWeightOpt W (swapRows r₀ r₁ I) y (setTwoRows mid r₀ r₁ b₀ b₁) r
          (veqv.symm (v₀, k)) =
      (WH.evalOpt (I r₁) (I r₀) (mid r₀) (mid r₁) b₀ b₁ *
        W.evalOpt (I r₁) y b₀ (v₀.1.vert r₀.castSucc) (r r₀) k *
        W.evalOpt (I r₀) y b₁ k (r r₁) (v₀.1.vert r₁.succ)) * rest := by
    intro b₀ b₁ k
    change WH.evalOpt (I r₁) (I r₀) (mid r₀) (mid r₁) b₀ b₁ *
      colWeightOpt W (swapRows r₀ r₁ I) y (setTwoRows mid r₀ r₁ b₀ b₁) r (updV v₀.1 k) = _
    unfold colWeightOpt
    rw [hprod_split, hother b₀ b₁ v₀ k, hother_k v₀ k, hr0_swap, hr1_swap, hr0_succ,
      hr0_cast, hr1_succ, hupd_apply, hset_r0, hset_r1]
    dsimp only [rest]
    ring
  have htermR : ∀ b₀ b₁ k : Bool,
      colWeightOpt W I y mid (setTwoRows r r₀ r₁ b₀ b₁) (veqv.symm (v₀, k)) *
        WH.evalOpt (I r₁) (I r₀) b₀ b₁ (r r₀) (r r₁) =
      (W.evalOpt (I r₀) y (mid r₀) (v₀.1.vert r₀.castSucc) b₀ k *
        W.evalOpt (I r₁) y (mid r₁) k b₁ (v₀.1.vert r₁.succ) *
        WH.evalOpt (I r₁) (I r₀) b₀ b₁ (r r₀) (r r₁)) * rest := by
    intro b₀ b₁ k
    change colWeightOpt W I y mid (setTwoRows r r₀ r₁ b₀ b₁) (updV v₀.1 k) *
      WH.evalOpt (I r₁) (I r₀) b₀ b₁ (r r₀) (r r₁) = _
    unfold colWeightOpt; rw [hprod_split]
    have hoth' : ∏ row ∈ (Finset.univ.erase r₁).erase r₀,
        W.evalOpt (I row) y (mid row) ((updV v₀.1 k).vert row.castSucc)
          (setTwoRows r r₀ r₁ b₀ b₁ row) ((updV v₀.1 k).vert row.succ) = rest := by
      dsimp only [rest]; rw [← hother_k v₀ k]
      refine Finset.prod_congr rfl fun row hrow ↦ ?_
      have h0 : row ≠ r₀ := (Finset.mem_erase.mp hrow).1
      have h1 : row ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hrow).2).1
      simp [h0, h1]
    rw [hoth', hr0_succ, hr0_cast, hr1_succ, hupd_apply, hset_r0, hset_r1]
    dsimp only [rest]; ring
  have hsumL :
      (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ k : Bool,
        WH.evalOpt (I r₁) (I r₀) (mid r₀) (mid r₁) b₀ b₁ *
          colWeightOpt W (swapRows r₀ r₁ I) y (setTwoRows mid r₀ r₁ b₀ b₁) r
            (veqv.symm (v₀, k))) =
      (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ k : Bool,
        WH.evalOpt (I r₁) (I r₀) (mid r₀) (mid r₁) b₀ b₁ *
          W.evalOpt (I r₁) y b₀ (v₀.1.vert r₀.castSucc) (r r₀) k *
          W.evalOpt (I r₀) y b₁ k (r r₁) (v₀.1.vert r₁.succ)) * rest := by
    conv_rhs => rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
    conv_rhs => rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    conv_rhs => rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ htermL b₀ b₁ k
  have hsumR :
      (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ k : Bool,
        colWeightOpt W I y mid (setTwoRows r r₀ r₁ b₀ b₁) (veqv.symm (v₀, k)) *
          WH.evalOpt (I r₁) (I r₀) b₀ b₁ (r r₀) (r r₁)) =
      (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ k : Bool,
        W.evalOpt (I r₀) y (mid r₀) (v₀.1.vert r₀.castSucc) b₀ k *
          W.evalOpt (I r₁) y (mid r₁) k b₁ (v₀.1.vert r₁.succ) *
          WH.evalOpt (I r₁) (I r₀) b₀ b₁ (r r₀) (r r₁)) * rest := by
    conv_rhs => rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
    conv_rhs => rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    conv_rhs => rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ htermR b₀ b₁ k
  rw [hsumL, hsumR]
  congr 1
  exact hyb (I r₀) (I r₁) y (mid r₀) (mid r₁)
    (v₀.1.vert r₀.castSucc) (v₀.1.vert r₁.succ) (r r₀) (r r₁)

/-- The horizontal train argument on an `n × m` lattice: moving a horizontal cross vertex
`WH (I r₁) (I r₀)` from the left boundary of adjacent rows `(r₀, r₁)` to the right boundary
swaps the row spectral parameters `I r₀` and `I r₁` while summing over internal boundary states. -/
theorem horizontal_train_argument {α : Type*} {β : Type*} {R : Type*} [CommSemiring R]
    (W : Weights α β R) (WH : HCrossWeights α R) (hyb : HorizontalYangBaxter W WH)
    {n m : ℕ} (bc : BoundaryCondition n m) (I : Fin n → α) (J : Fin m → β)
    {i : ℕ} (hi : i + 1 < n) :
    let r₀ : Fin n := ⟨i, by omega⟩
    let r₁ : Fin n := ⟨i + 1, hi⟩
    ∑ h₀ : Bool, ∑ h₁ : Bool,
      WH.evalOpt (I r₁) (I r₀) (bc.left r₀) (bc.left r₁) h₀ h₁ *
        partitionFunction W (swapRows r₀ r₁ I) J
          { bc with left := setTwoRows bc.left r₀ r₁ h₀ h₁ } =
    ∑ h₀ : Bool, ∑ h₁ : Bool,
      partitionFunction W I J
        { bc with right := setTwoRows bc.right r₀ r₁ h₀ h₁ } *
      WH.evalOpt (I r₁) (I r₀) h₀ h₁ (bc.right r₀) (bc.right r₁) := by
  intro r₀ r₁
  have hrne : r₀ ≠ r₁ := by simp [r₀, r₁, Fin.ext_iff]
  induction m with
  | zero =>
    simp only [partitionFunction_zero_cols]
    by_cases hother : ∀ r : Fin n, r ≠ r₀ → r ≠ r₁ → bc.left r = bc.right r
    · have hl : ∀ h₀ h₁ : Bool,
          (setTwoRows bc.left r₀ r₁ h₀ h₁ = bc.right) ↔
            (h₀ = bc.right r₀ ∧ h₁ = bc.right r₁) := by
        intro h₀ h₁; constructor
        · intro heq
          have h0 := congrFun heq r₀; have h1 := congrFun heq r₁
          simp only [setTwoRows_apply, Function.update_apply, hrne, ↓reduceIte] at h0 h1
          exact ⟨h0, h1⟩
        · rintro ⟨rfl, rfl⟩; ext r; simp only [setTwoRows_apply, Function.update_apply]
          split_ifs with h1 h2 <;> simp_all [hother r]
      have hr : ∀ h₀ h₁ : Bool,
          (bc.left = setTwoRows bc.right r₀ r₁ h₀ h₁) ↔
            (h₀ = bc.left r₀ ∧ h₁ = bc.left r₁) := by
        intro h₀ h₁; constructor
        · intro heq
          have h0 := congrFun heq r₀; have h1 := congrFun heq r₁
          simp only [setTwoRows_apply, Function.update_apply, hrne, ↓reduceIte] at h0 h1
          exact ⟨h0.symm, h1.symm⟩
        · rintro ⟨rfl, rfl⟩; ext r; simp only [setTwoRows_apply, Function.update_apply]
          split_ifs with h1 h2 <;> simp_all [hother r]
      simp_rw [hl, hr, Fintype.sum_bool]
      rcases bc.left r₀ with _ | _ <;> rcases bc.left r₁ with _ | _ <;>
        rcases bc.right r₀ with _ | _ <;> rcases bc.right r₁ with _ | _ <;> simp
    · have hl : ∀ h₀ h₁ : Bool, setTwoRows bc.left r₀ r₁ h₀ h₁ ≠ bc.right := fun h₀ h₁ heq ↦
        hother fun r hr0 hr1 ↦ by
          have h := congrFun heq r
          simp only [setTwoRows_apply, Function.update_apply, hr1, hr0, ↓reduceIte] at h; exact h
      have hr : ∀ h₀ h₁ : Bool, bc.left ≠ setTwoRows bc.right r₀ r₁ h₀ h₁ := fun h₀ h₁ heq ↦
        hother fun r hr0 hr1 ↦ by
          have h := congrFun heq r
          simp only [setTwoRows_apply, Function.update_apply, hr1, hr0, ↓reduceIte] at h; exact h
      simp [hl, hr]
  | succ m ih =>
    simp_rw [partitionFunction_succ_cols]
    let J' : Fin m → β := fun c ↦ J c.castSucc
    let y : β := J (Fin.last m)
    let t : Bool := bc.top (Fin.last m)
    let b : Bool := bc.bottom (Fin.last m)
    have hlhs :
        (∑ h₀ : Bool, ∑ h₁ : Bool,
          WH.evalOpt (I r₁) (I r₀) (bc.left r₀) (bc.left r₁) h₀ h₁ *
            ∑ mid : Fin n → Bool,
              partitionFunction W (swapRows r₀ r₁ I) J'
                (restrictCols { bc with left := setTwoRows bc.left r₀ r₁ h₀ h₁ } mid) *
              ∑ v : ColVerts n t b, colWeightOpt W (swapRows r₀ r₁ I) y mid bc.right v) =
        ∑ mid : Fin n → Bool,
          (∑ h₀ : Bool, ∑ h₁ : Bool,
            WH.evalOpt (I r₁) (I r₀) (bc.left r₀) (bc.left r₁) h₀ h₁ *
              partitionFunction W (swapRows r₀ r₁ I) J'
                { restrictCols bc mid with left := setTwoRows bc.left r₀ r₁ h₀ h₁ }) *
          ∑ v : ColVerts n t b, colWeightOpt W (swapRows r₀ r₁ I) y mid bc.right v := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
      refine Finset.sum_congr rfl fun mid _ ↦ ?_
      rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun h₀ _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun h₁ _ ↦ ?_
      have hrc : restrictCols { bc with left := setTwoRows bc.left r₀ r₁ h₀ h₁ } mid =
          { restrictCols bc mid with left := setTwoRows bc.left r₀ r₁ h₀ h₁ } := rfl
      rw [hrc]
      ring
    rw [hlhs]
    have hih_mid : ∀ mid : Fin n → Bool,
        (∑ h₀ : Bool, ∑ h₁ : Bool,
          WH.evalOpt (I r₁) (I r₀) (bc.left r₀) (bc.left r₁) h₀ h₁ *
            partitionFunction W (swapRows r₀ r₁ I) J'
              { restrictCols bc mid with left := setTwoRows bc.left r₀ r₁ h₀ h₁ }) =
        ∑ i₃ : Bool, ∑ j₃ : Bool,
          partitionFunction W I J'
            (restrictCols bc (setTwoRows mid r₀ r₁ i₃ j₃)) *
            WH.evalOpt (I r₁) (I r₀) i₃ j₃ (mid r₀) (mid r₁) := by
      intro mid
      have h := ih (restrictCols bc mid) J'
      dsimp only at h ⊢; exact h
    simp_rw [hih_mid]
    let twoRowEquiv : ((Fin n → Bool) × Bool × Bool) ≃ ((Fin n → Bool) × Bool × Bool) :=
      { toFun := fun p ↦ (setTwoRows p.1 r₀ r₁ p.2.1 p.2.2, p.1 r₀, p.1 r₁)
        invFun := fun p ↦ (setTwoRows p.1 r₀ r₁ p.2.1 p.2.2, p.1 r₀, p.1 r₁)
        left_inv := fun p ↦ by
          rcases p with ⟨f, b₀, b₁⟩; ext r
          · simp only [setTwoRows_apply, Function.update_apply]; split_ifs with h1 h2 <;> simp_all
          · simp [hrne]
          · simp
        right_inv := fun p ↦ by
          rcases p with ⟨f, b₀, b₁⟩; ext r
          · simp only [setTwoRows_apply, Function.update_apply]; split_ifs with h1 h2 <;> simp_all
          · simp [hrne]
          · simp }
    have hreindex :
        (∑ mid : Fin n → Bool,
          (∑ i₃ : Bool, ∑ j₃ : Bool,
            partitionFunction W I J' (restrictCols bc (setTwoRows mid r₀ r₁ i₃ j₃)) *
              WH.evalOpt (I r₁) (I r₀) i₃ j₃ (mid r₀) (mid r₁)) *
          ∑ v : ColVerts n t b, colWeightOpt W (swapRows r₀ r₁ I) y mid bc.right v) =
        ∑ mid : Fin n → Bool,
          partitionFunction W I J' (restrictCols bc mid) *
          (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ v : ColVerts n t b,
            WH.evalOpt (I r₁) (I r₀) (mid r₀) (mid r₁) b₀ b₁ *
              colWeightOpt W (swapRows r₀ r₁ I) y (setTwoRows mid r₀ r₁ b₀ b₁) bc.right v) := by
      have h2 := twoRowEquiv.sum_comp (fun p : (Fin n → Bool) × Bool × Bool ↦
        partitionFunction W I J' (restrictCols bc p.1) *
          (WH.evalOpt (I r₁) (I r₀) (p.1 r₀) (p.1 r₁) p.2.1 p.2.2 *
            ∑ v : ColVerts n t b,
              colWeightOpt W (swapRows r₀ r₁ I) y (setTwoRows p.1 r₀ r₁ p.2.1 p.2.2) bc.right v))
      have hlhs_prod :
          (∑ mid : Fin n → Bool,
            (∑ i₃ : Bool, ∑ j₃ : Bool,
              partitionFunction W I J' (restrictCols bc (setTwoRows mid r₀ r₁ i₃ j₃)) *
                WH.evalOpt (I r₁) (I r₀) i₃ j₃ (mid r₀) (mid r₁)) *
            ∑ v : ColVerts n t b, colWeightOpt W (swapRows r₀ r₁ I) y mid bc.right v) =
          ∑ p : (Fin n → Bool) × Bool × Bool,
            partitionFunction W I J' (restrictCols bc (setTwoRows p.1 r₀ r₁ p.2.1 p.2.2)) *
              WH.evalOpt (I r₁) (I r₀) p.2.1 p.2.2 (p.1 r₀) (p.1 r₁) *
              ∑ v : ColVerts n t b, colWeightOpt W (swapRows r₀ r₁ I) y p.1 bc.right v := by
        simp only [Fintype.sum_prod_type, Finset.sum_mul]
      have hrhs_prod :
          (∑ mid : Fin n → Bool,
            partitionFunction W I J' (restrictCols bc mid) *
            (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ v : ColVerts n t b,
              WH.evalOpt (I r₁) (I r₀) (mid r₀) (mid r₁) b₀ b₁ *
                colWeightOpt W (swapRows r₀ r₁ I) y
                  (setTwoRows mid r₀ r₁ b₀ b₁) bc.right v)) =
          ∑ p : (Fin n → Bool) × Bool × Bool,
            partitionFunction W I J' (restrictCols bc p.1) *
              (WH.evalOpt (I r₁) (I r₀) (p.1 r₀) (p.1 r₁) p.2.1 p.2.2 *
                ∑ v : ColVerts n t b,
                  colWeightOpt W (swapRows r₀ r₁ I) y
                    (setTwoRows p.1 r₀ r₁ p.2.1 p.2.2) bc.right v) := by
        simp only [Fintype.sum_prod_type, Finset.mul_sum]
      have hleft :
          (∑ p : (Fin n → Bool) × Bool × Bool,
            partitionFunction W I J' (restrictCols bc (setTwoRows p.1 r₀ r₁ p.2.1 p.2.2)) *
              WH.evalOpt (I r₁) (I r₀) p.2.1 p.2.2 (p.1 r₀) (p.1 r₁) *
              ∑ v : ColVerts n t b, colWeightOpt W (swapRows r₀ r₁ I) y p.1 bc.right v) =
          ∑ p : (Fin n → Bool) × Bool × Bool,
            partitionFunction W I J' (restrictCols bc (twoRowEquiv p).1) *
              (WH.evalOpt (I r₁) (I r₀) ((twoRowEquiv p).1 r₀)
                ((twoRowEquiv p).1 r₁) (twoRowEquiv p).2.1 (twoRowEquiv p).2.2 *
                ∑ v : ColVerts n t b,
                  colWeightOpt W (swapRows r₀ r₁ I) y
                    (setTwoRows (twoRowEquiv p).1 r₀ r₁
                      (twoRowEquiv p).2.1 (twoRowEquiv p).2.2) bc.right v) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hback : setTwoRows (twoRowEquiv p).1 r₀ r₁
            (twoRowEquiv p).2.1 (twoRowEquiv p).2.2 = p.1 :=
          congrArg Prod.fst (twoRowEquiv.left_inv p)
        rw [hback]
        simp only [twoRowEquiv, Equiv.coe_fn_mk, restrictCols, setTwoRows_apply,
          Function.update_apply, hrne, ↓reduceIte, mul_assoc]
      rw [hlhs_prod, hrhs_prod, hleft, h2]
    rw [hreindex]
    have hstep_mid :
        (∑ mid : Fin n → Bool,
          partitionFunction W I J' (restrictCols bc mid) *
          (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ v : ColVerts n t b,
            WH.evalOpt (I r₁) (I r₀) (mid r₀) (mid r₁) b₀ b₁ *
              colWeightOpt W (swapRows r₀ r₁ I) y (setTwoRows mid r₀ r₁ b₀ b₁) bc.right v)) =
        ∑ mid : Fin n → Bool,
          partitionFunction W I J' (restrictCols bc mid) *
          (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ v : ColVerts n t b,
            colWeightOpt W I y mid (setTwoRows bc.right r₀ r₁ b₀ b₁) v *
              WH.evalOpt (I r₁) (I r₀) b₀ b₁ (bc.right r₀) (bc.right r₁)) := by
      refine Finset.sum_congr rfl fun mid _ ↦ ?_
      congr 1
      have hstep := colWeightOpt_step W WH hyb I y hi mid bc.right t b
      dsimp only at hstep; exact hstep
    rw [hstep_mid]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun mid _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hrc : restrictCols
        { bc with right := setTwoRows bc.right r₀ r₁ b₀ b₁ } mid = restrictCols bc mid := rfl
    dsimp only [J', y]
    rw [hrc]
    ring

/-- Empty-left specialization of `horizontal_train_argument`: when `bc.left r₀ = false` and
`bc.left r₁ = false`, the left-attached cross vertex reduces to a single `WH.a₁ (I r₁) (I r₀)`
factor. -/
theorem horizontal_train_argument_emptyLeft {α : Type*} {β : Type*} {R : Type*} [CommSemiring R]
    (W : Weights α β R) (WH : HCrossWeights α R) (hyb : HorizontalYangBaxter W WH)
    {n m : ℕ} (bc : BoundaryCondition n m) (I : Fin n → α) (J : Fin m → β)
    {i : ℕ} (hi : i + 1 < n)
    (hl₀ : bc.left ⟨i, by omega⟩ = false) (hl₁ : bc.left ⟨i + 1, hi⟩ = false) :
    let r₀ : Fin n := ⟨i, by omega⟩
    let r₁ : Fin n := ⟨i + 1, hi⟩
    WH.a₁ (I r₁) (I r₀) * partitionFunction W (swapRows r₀ r₁ I) J bc =
      ∑ h₀ : Bool, ∑ h₁ : Bool,
        partitionFunction W I J
          { bc with right := setTwoRows bc.right r₀ r₁ h₀ h₁ } *
        WH.evalOpt (I r₁) (I r₀) h₀ h₁ (bc.right r₀) (bc.right r₁) := by
  intro r₀ r₁
  have hl₀' : bc.left r₀ = false := hl₀
  have hl₁' : bc.left r₁ = false := hl₁
  have htr :
      (∑ h₀ : Bool, ∑ h₁ : Bool,
        WH.evalOpt (I r₁) (I r₀) (bc.left r₀) (bc.left r₁) h₀ h₁ *
          partitionFunction W (swapRows r₀ r₁ I) J
            { bc with left := setTwoRows bc.left r₀ r₁ h₀ h₁ }) =
      ∑ h₀ : Bool, ∑ h₁ : Bool,
        partitionFunction W I J
          { bc with right := setTwoRows bc.right r₀ r₁ h₀ h₁ } *
        WH.evalOpt (I r₁) (I r₀) h₀ h₁ (bc.right r₀) (bc.right r₁) :=
    horizontal_train_argument W WH hyb bc I J hi
  have hset00 : ({ bc with left := setTwoRows bc.left r₀ r₁ false false } :
      BoundaryCondition n m) = bc := by
    ext r <;> simp only [setTwoRows_apply, Function.update_apply]
    split_ifs with h1 h2
    · subst h1; exact hl₁'.symm
    · subst h2; exact hl₀'.symm
    · rfl
  conv at htr =>
    lhs
    simp only [Fintype.sum_bool, hl₀', hl₁', HCrossWeights.evalOpt_def,
      hCrossVertexTypeOfEdges_def, HCrossWeights.eval_def, zero_mul, zero_add]
  rw [hset00] at htr
  exact htr

/-! ### Vertical Train Argument -/

@[ext]
private structure RowHoriz (m : ℕ) (l r : Bool) where
  horiz : Fin (m + 1) → Bool
  left_eq : horiz 0 = l
  right_eq : horiz (Fin.last m) = r

private def RowHoriz.equivSubtype (m : ℕ) (l r : Bool) :
    RowHoriz m l r ≃ { h : Fin (m + 1) → Bool // h 0 = l ∧ h (Fin.last m) = r } where
  toFun h := ⟨h.horiz, h.left_eq, h.right_eq⟩
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv h := by cases h; rfl
  right_inv p := by rcases p with ⟨h, hh⟩; rfl

private instance instFintypeRowHoriz (m : ℕ) (l r : Bool) : Fintype (RowHoriz m l r) :=
  Fintype.ofEquiv _ (RowHoriz.equivSubtype m l r).symm

private def rowWeightOpt {α : Type*} {β : Type*} {R : Type*} [CommSemiring R]
    {m : ℕ} (W : Weights α β R) (x : α) (J : Fin m → β)
    (t b : Fin m → Bool) {l r : Bool} (h : RowHoriz m l r) : R :=
  ∏ col : Fin m, W.evalOpt x (J col) (h.horiz col.castSucc) (t col) (h.horiz col.succ) (b col)

private def restrictRows {n m : ℕ} (bc : BoundaryCondition (n + 1) m) (mid : Fin m → Bool) :
    BoundaryCondition n m where
  left r := bc.left r.castSucc
  right r := bc.right r.castSucc
  top := bc.top
  bottom := mid

private def edgeArraysSuccRowEquiv {n m : ℕ} (bc : BoundaryCondition (n + 1) m) :
    EdgeArrays (n + 1) m bc ≃
      Σ mid : Fin m → Bool,
        EdgeArrays n m (restrictRows bc mid) ×
          RowHoriz m (bc.left (Fin.last n)) (bc.right (Fin.last n)) where
  toFun e :=
    ⟨fun c ↦ e.vert (Fin.castSucc (Fin.last n)) c,
      { horiz := fun r k ↦ e.horiz r.castSucc k
        vert := fun k c ↦ e.vert k.castSucc c
        left_eq := fun r ↦ e.left_eq r.castSucc
        right_eq := fun r ↦ e.right_eq r.castSucc
        top_eq := fun c ↦ e.top_eq c
        bottom_eq := fun _ ↦ rfl },
      { horiz := fun k ↦ e.horiz (Fin.last n) k
        left_eq := e.left_eq (Fin.last n)
        right_eq := e.right_eq (Fin.last n) }⟩
  invFun p :=
    { horiz := fun r ↦ Fin.lastCases (p.2.2.horiz) (p.2.1.horiz) r
      vert := fun k ↦ Fin.lastCases (bc.bottom) (p.2.1.vert) k
      left_eq := fun r ↦ by
        refine Fin.lastCases ?_ (fun r' ↦ ?_) r
        · rw [Fin.lastCases_last]; exact p.2.2.left_eq
        · rw [Fin.lastCases_castSucc]; exact p.2.1.left_eq r'
      right_eq := fun r ↦ by
        refine Fin.lastCases ?_ (fun r' ↦ ?_) r
        · rw [Fin.lastCases_last]; exact p.2.2.right_eq
        · rw [Fin.lastCases_castSucc]; exact p.2.1.right_eq r'
      top_eq := fun c ↦ by
        change Fin.lastCases (bc.bottom) (p.2.1.vert) (Fin.castSucc 0) c = bc.top c
        rw [Fin.lastCases_castSucc]
        exact p.2.1.top_eq c
      bottom_eq := fun c ↦ by rw [Fin.lastCases_last] }
  left_inv e := by
    ext r k
    · refine Fin.lastCases ?_ (fun r' ↦ ?_) r <;> simp
    · refine Fin.lastCases ?_ (fun k' ↦ ?_) r
      · simp [e.bottom_eq k]
      · simp
  right_inv p := by
    rcases p with ⟨mid, ⟨hT, vT, hlT, hrT, htT, hbT⟩, ⟨hB, hlB, hrB⟩⟩
    have hmid : (fun c ↦ Fin.lastCases bc.bottom vT (Fin.castSucc (Fin.last n)) c) = mid :=
      funext fun c ↦ (congrFun (Fin.lastCases_castSucc (Fin.last n)) c).trans (hbT c)
    subst hmid
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
    · ext r <;> simp
    · ext k; simp

private theorem edgeArraysSuccRow_weightOpt {α : Type*} {β : Type*} {R : Type*} [CommSemiring R]
    {n m : ℕ} (W : Weights α β R) (I : Fin (n + 1) → α) (J : Fin m → β)
    (bc : BoundaryCondition (n + 1) m) (mid : Fin m → Bool)
    (eT : EdgeArrays n m (restrictRows bc mid))
    (hB : RowHoriz m (bc.left (Fin.last n)) (bc.right (Fin.last n))) :
    ((edgeArraysSuccRowEquiv bc).symm ⟨mid, eT, hB⟩).weightOpt W I J =
      eT.weightOpt W (fun r ↦ I r.castSucc) J *
        rowWeightOpt W (I (Fin.last n)) J mid bc.bottom hB := by
  unfold EdgeArrays.weightOpt rowWeightOpt
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun r _ ↦ Finset.prod_congr rfl fun c _ ↦ ?_
    change W.evalOpt (I r.castSucc) (J c)
      (Fin.lastCases hB.horiz eT.horiz r.castSucc c.castSucc)
      (Fin.lastCases bc.bottom eT.vert r.castSucc.castSucc c)
      (Fin.lastCases hB.horiz eT.horiz r.castSucc c.succ)
      (Fin.lastCases bc.bottom eT.vert r.succ.castSucc c) = _
    rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
  · refine Finset.prod_congr rfl fun c _ ↦ ?_
    change W.evalOpt (I (Fin.last n)) (J c)
      (Fin.lastCases hB.horiz eT.horiz (Fin.last n) c.castSucc)
      (Fin.lastCases bc.bottom eT.vert (Fin.last n).castSucc c)
      (Fin.lastCases hB.horiz eT.horiz (Fin.last n) c.succ)
      (Fin.lastCases bc.bottom eT.vert (Fin.last (n + 1)) c) = _
    rw [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.lastCases_last, eT.bottom_eq c]
    rfl

private theorem partitionFunction_zero_rows {α : Type*} {β : Type*} {R : Type*} [CommSemiring R]
    {m : ℕ} (W : Weights α β R) (I : Fin 0 → α) (J : Fin m → β)
    (bc : BoundaryCondition 0 m) :
    partitionFunction W I J bc = if bc.top = bc.bottom then 1 else 0 := by
  classical
  split_ifs with htb
  · let e₀ : EdgeArrays 0 m bc :=
      { horiz := fun r _ ↦ Fin.elim0 r
        vert := fun _ c ↦ bc.top c
        left_eq := fun r ↦ Fin.elim0 r
        right_eq := fun r ↦ Fin.elim0 r
        top_eq := fun _ ↦ rfl
        bottom_eq := fun c ↦ congrFun htb c }
    have hunique : ∀ e : EdgeArrays 0 m bc, e = e₀ := by
      intro e; ext r k
      · exact Fin.elim0 r
      · fin_cases r; exact e.top_eq k
    let : Unique (EdgeArrays 0 m bc) := { default := e₀, uniq := hunique }
    rw [partitionFunction_eq_sum_edgeArrays, Fintype.sum_unique]
    simp [EdgeArrays.weightOpt]
  · rw [partitionFunction_eq_sum_edgeArrays, Finset.sum_eq_zero]
    intro e _
    exfalso; apply htb; ext c
    calc bc.top c = e.vert 0 c := (e.top_eq c).symm
      _ = e.vert (Fin.last 0) c := rfl
      _ = bc.bottom c := e.bottom_eq c

private theorem partitionFunction_succ_rows {α : Type*} {β : Type*} {R : Type*} [CommSemiring R]
    {n m : ℕ} (W : Weights α β R) (I : Fin (n + 1) → α) (J : Fin m → β)
    (bc : BoundaryCondition (n + 1) m) :
    partitionFunction W I J bc =
      ∑ mid : Fin m → Bool,
        partitionFunction W (fun r ↦ I r.castSucc) J (restrictRows bc mid) *
          ∑ h : RowHoriz m (bc.left (Fin.last n)) (bc.right (Fin.last n)),
            rowWeightOpt W (I (Fin.last n)) J mid bc.bottom h := by
  rw [partitionFunction_eq_sum_edgeArrays]
  have hrew :
      (∑ e : EdgeArrays (n + 1) m bc, e.weightOpt W I J) =
      ∑ e : EdgeArrays (n + 1) m bc,
        ((edgeArraysSuccRowEquiv bc).symm (edgeArraysSuccRowEquiv bc e)).weightOpt W I J :=
    Finset.sum_congr rfl fun e _ ↦ by rw [(edgeArraysSuccRowEquiv bc).symm_apply_apply e]
  rw [hrew, (edgeArraysSuccRowEquiv bc).sum_comp
    (fun p ↦ ((edgeArraysSuccRowEquiv bc).symm p).weightOpt W I J)]
  have hsig := Fintype.sum_sigma
    (fun p : Σ mid : Fin m → Bool,
      EdgeArrays n m (restrictRows bc mid) ×
        RowHoriz m (bc.left (Fin.last n)) (bc.right (Fin.last n)) ↦
      ((edgeArraysSuccRowEquiv bc).symm p).weightOpt W I J)
  rw [hsig]
  refine Finset.sum_congr rfl fun mid _ ↦ ?_
  rw [partitionFunction_eq_sum_edgeArrays, Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun eT _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun hB _ ↦ edgeArraysSuccRow_weightOpt W I J bc mid eT hB

private theorem rowWeightOpt_step {α : Type*} {β : Type*} {R : Type*} [CommSemiring R]
    {m : ℕ} (W : Weights α β R) (WV : VCrossWeights β R)
    (vyb : VerticalYangBaxter W WV) (x : α) (J : Fin m → β)
    {j : ℕ} (hj : j + 1 < m) (mid b : Fin m → Bool) (l r sw se : Bool) :
    let c₀ : Fin m := ⟨j, by omega⟩
    let c₁ : Fin m := ⟨j + 1, hj⟩
    ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ h : RowHoriz m l r,
      rowWeightOpt W x (swapCols c₀ c₁ J) mid (setTwoCols b c₀ c₁ b₀ b₁) h *
        WV.evalOpt (J c₁) (J c₀) b₀ b₁ sw se =
    ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ h : RowHoriz m l r,
      WV.evalOpt (J c₁) (J c₀) (mid c₀) (mid c₁) b₀ b₁ *
        rowWeightOpt W x J (setTwoCols mid c₀ c₁ b₀ b₁) (setTwoCols b c₀ c₁ sw se) h := by
  intro c₀ c₁
  have hcne : c₀ ≠ c₁ := by simp [c₀, c₁, Fin.ext_iff]
  let idx : Fin (m + 1) := c₁.castSucc
  have hidx0 : idx ≠ 0 := by simp [idx, c₁, Fin.ext_iff]
  have hidxlast : idx ≠ Fin.last m := by simp [idx, c₁, Fin.ext_iff]; omega
  let updH : RowHoriz m l r → Bool → RowHoriz m l r := fun h k ↦
    { horiz := Function.update h.horiz idx k
      left_eq := by rw [Function.update_of_ne hidx0.symm]; exact h.left_eq
      right_eq := by rw [Function.update_of_ne hidxlast.symm]; exact h.right_eq }
  have hupd_apply : ∀ (h : RowHoriz m l r) (k : Bool), (updH h k).horiz idx = k := fun _ _ ↦ by
    simp [updH]
  have hupd_upd : ∀ (h : RowHoriz m l r) (k₁ k₂ : Bool), updH (updH h k₁) k₂ = updH h k₂ := by
    intro h k₁ k₂; ext k; simp [updH]
  have hupd_self : ∀ h : RowHoriz m l r, updH h (h.horiz idx) = h := by
    intro h; ext k; simp [updH]
  let H0 := { h : RowHoriz m l r // h.horiz idx = false }
  let heqv : RowHoriz m l r ≃ H0 × Bool :=
    { toFun := fun h ↦ (⟨updH h false, hupd_apply h false⟩, h.horiz idx)
      invFun := fun p ↦ updH p.1.1 p.2
      left_inv := fun h ↦ by simp [hupd_upd, hupd_self]
      right_inv := fun p ↦ by
        rcases p with ⟨⟨h, hh0⟩, k⟩
        ext q
        · simp only [updH]
          by_cases hq : q = idx
          · subst hq; simp [hh0]
          · simp [hq]
        · exact hupd_apply h k }
  have hprod_split : ∀ (f : Fin m → R),
      ∏ col : Fin m, f col =
        (f c₀ * f c₁) * ∏ col ∈ (Finset.univ.erase c₁).erase c₀, f col := by
    intro f
    have hc0_mem : c₀ ∈ Finset.univ.erase c₁ := Finset.mem_erase.mpr ⟨hcne, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ c₁),
      ← Finset.mul_prod_erase (Finset.univ.erase c₁) f hc0_mem]
    ring
  have hother_k : ∀ (h₀ : H0) (k : Bool),
      ∏ col ∈ (Finset.univ.erase c₁).erase c₀,
        W.evalOpt x (J col) ((updH h₀.1 k).horiz col.castSucc) (mid col)
          ((updH h₀.1 k).horiz col.succ) (b col) =
      ∏ col ∈ (Finset.univ.erase c₁).erase c₀,
        W.evalOpt x (J col) (h₀.1.horiz col.castSucc) (mid col)
          (h₀.1.horiz col.succ) (b col) := by
    intro h₀ k
    refine Finset.prod_congr rfl fun col hcol ↦ ?_
    have h0 : col ≠ c₀ := (Finset.mem_erase.mp hcol).1
    have h1 : col ≠ c₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hcol).2).1
    have hh1 : (updH h₀.1 k).horiz col.castSucc = h₀.1.horiz col.castSucc := by
      have hne1 : col.castSucc ≠ idx := fun h ↦ h1 (Fin.castSucc_inj.mp h)
      simp [updH, hne1]
    have hh2 : (updH h₀.1 k).horiz col.succ = h₀.1.horiz col.succ := by
      have hne2 : col.succ ≠ idx := by
        intro h; apply h0; ext
        have hval := congrArg Fin.val h
        simp only [idx, c₁, c₀, Fin.val_succ, Fin.val_castSucc] at hval ⊢
        omega
      simp [updH, hne2]
    rw [hh1, hh2]
  have hc0_swap : swapCols c₀ c₁ J c₀ = J c₁ := by simp
  have hc1_swap : swapCols c₀ c₁ J c₁ = J c₀ := by simp
  have hc0_succ : c₀.succ = idx := by ext; simp [c₀, c₁, idx]
  have hc0_cast : ∀ (h₀ : H0) (k : Bool),
      (updH h₀.1 k).horiz c₀.castSucc = h₀.1.horiz c₀.castSucc := fun h₀ k ↦ by
    have hne : c₀.castSucc ≠ idx := by simp [c₀, c₁, idx, Fin.ext_iff]
    simp [updH, hne]
  have hc1_succ : ∀ (h₀ : H0) (k : Bool),
      (updH h₀.1 k).horiz c₁.succ = h₀.1.horiz c₁.succ := fun h₀ k ↦ by
    have hne : c₁.succ ≠ idx := by simp [c₁, idx, Fin.ext_iff]
    simp [updH, hne]
  have hset_c0 : ∀ (g : Fin m → Bool) (v₀ v₁ : Bool), setTwoCols g c₀ c₁ v₀ v₁ c₀ = v₀ :=
    fun g v₀ v₁ ↦ by simp [Function.update_of_ne hcne]
  have hset_c1 : ∀ (g : Fin m → Bool) (v₀ v₁ : Bool), setTwoCols g c₀ c₁ v₀ v₁ c₁ = v₁ :=
    fun g v₀ v₁ ↦ by simp
  simp_rw [← heqv.symm.sum_comp, Fintype.sum_prod_type]
  have hcomm : ∀ f : Bool → Bool → H0 → Bool → R,
      (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ h₀ : H0, ∑ k : Bool, f b₀ b₁ h₀ k) =
      ∑ h₀ : H0, ∑ b₀ : Bool, ∑ b₁ : Bool, ∑ k : Bool, f b₀ b₁ h₀ k := fun f ↦
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [hcomm, hcomm]
  refine Finset.sum_congr rfl fun h₀ _ ↦ ?_
  let rest := ∏ col ∈ (Finset.univ.erase c₁).erase c₀,
    W.evalOpt x (J col) (h₀.1.horiz col.castSucc) (mid col) (h₀.1.horiz col.succ) (b col)
  have htermL : ∀ b₀ b₁ k : Bool,
      rowWeightOpt W x (swapCols c₀ c₁ J) mid (setTwoCols b c₀ c₁ b₀ b₁) (heqv.symm (h₀, k)) *
        WV.evalOpt (J c₁) (J c₀) b₀ b₁ sw se =
      (W.evalOpt x (J c₁) (h₀.1.horiz c₀.castSucc) (mid c₀) k b₀ *
        W.evalOpt x (J c₀) k (mid c₁) (h₀.1.horiz c₁.succ) b₁ *
        WV.evalOpt (J c₁) (J c₀) b₀ b₁ sw se) * rest := by
    intro b₀ b₁ k
    change rowWeightOpt W x (swapCols c₀ c₁ J) mid (setTwoCols b c₀ c₁ b₀ b₁) (updH h₀.1 k) *
      WV.evalOpt (J c₁) (J c₀) b₀ b₁ sw se = _
    unfold rowWeightOpt; rw [hprod_split]
    have hothL : ∏ col ∈ (Finset.univ.erase c₁).erase c₀,
        W.evalOpt x (swapCols c₀ c₁ J col) ((updH h₀.1 k).horiz col.castSucc) (mid col)
          ((updH h₀.1 k).horiz col.succ) (setTwoCols b c₀ c₁ b₀ b₁ col) = rest := by
      dsimp only [rest]; rw [← hother_k h₀ k]
      refine Finset.prod_congr rfl fun col hcol ↦ ?_
      have h0 : col ≠ c₀ := (Finset.mem_erase.mp hcol).1
      have h1 : col ≠ c₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hcol).2).1
      have hswap : swapCols c₀ c₁ J col = J col := by
        simp [Equiv.swap_apply_of_ne_of_ne h0 h1]
      rw [hswap]
      simp [h0, h1]
    rw [hothL, hc0_swap, hc1_swap, hc0_succ, hc0_cast, hc1_succ, hupd_apply, hset_c0, hset_c1]
    dsimp only [rest]; ring
  have htermR : ∀ b₀ b₁ k : Bool,
      WV.evalOpt (J c₁) (J c₀) (mid c₀) (mid c₁) b₀ b₁ *
        rowWeightOpt W x J (setTwoCols mid c₀ c₁ b₀ b₁) (setTwoCols b c₀ c₁ sw se)
          (heqv.symm (h₀, k)) =
      (WV.evalOpt (J c₁) (J c₀) (mid c₀) (mid c₁) b₀ b₁ *
        W.evalOpt x (J c₀) (h₀.1.horiz c₀.castSucc) b₀ k sw *
        W.evalOpt x (J c₁) k b₁ (h₀.1.horiz c₁.succ) se) * rest := by
    intro b₀ b₁ k
    change WV.evalOpt (J c₁) (J c₀) (mid c₀) (mid c₁) b₀ b₁ *
      rowWeightOpt W x J (setTwoCols mid c₀ c₁ b₀ b₁) (setTwoCols b c₀ c₁ sw se) (updH h₀.1 k) = _
    unfold rowWeightOpt; rw [hprod_split]
    have hothR : ∏ col ∈ (Finset.univ.erase c₁).erase c₀,
        W.evalOpt x (J col) ((updH h₀.1 k).horiz col.castSucc) (setTwoCols mid c₀ c₁ b₀ b₁ col)
          ((updH h₀.1 k).horiz col.succ) (setTwoCols b c₀ c₁ sw se col) = rest := by
      dsimp only [rest]; rw [← hother_k h₀ k]
      refine Finset.prod_congr rfl fun col hcol ↦ ?_
      have h0 : col ≠ c₀ := (Finset.mem_erase.mp hcol).1
      have h1 : col ≠ c₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hcol).2).1
      simp [h0, h1]
    rw [hothR, hc0_succ, hc0_cast, hc1_succ, hupd_apply,
      hset_c0 mid, hset_c1 mid, hset_c0 b, hset_c1 b]
    dsimp only [rest]; ring
  have hsumL :
      (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ k : Bool,
        rowWeightOpt W x (swapCols c₀ c₁ J) mid (setTwoCols b c₀ c₁ b₀ b₁) (heqv.symm (h₀, k)) *
          WV.evalOpt (J c₁) (J c₀) b₀ b₁ sw se) =
      (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ k : Bool,
        W.evalOpt x (J c₁) (h₀.1.horiz c₀.castSucc) (mid c₀) k b₀ *
          W.evalOpt x (J c₀) k (mid c₁) (h₀.1.horiz c₁.succ) b₁ *
          WV.evalOpt (J c₁) (J c₀) b₀ b₁ sw se) * rest := by
    conv_rhs => rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
    conv_rhs => rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    conv_rhs => rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ htermL b₀ b₁ k
  have hsumR :
      (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ k : Bool,
        WV.evalOpt (J c₁) (J c₀) (mid c₀) (mid c₁) b₀ b₁ *
          rowWeightOpt W x J (setTwoCols mid c₀ c₁ b₀ b₁) (setTwoCols b c₀ c₁ sw se)
            (heqv.symm (h₀, k))) =
      (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ k : Bool,
        WV.evalOpt (J c₁) (J c₀) (mid c₀) (mid c₁) b₀ b₁ *
          W.evalOpt x (J c₀) (h₀.1.horiz c₀.castSucc) b₀ k sw *
          W.evalOpt x (J c₁) k b₁ (h₀.1.horiz c₁.succ) se) * rest := by
    conv_rhs => rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₀ _ ↦ ?_
    conv_rhs => rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
    conv_rhs => rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ htermR b₀ b₁ k
  rw [hsumL, hsumR]
  congr 1
  exact vyb x (J c₀) (J c₁) (mid c₀) (mid c₁)
    (h₀.1.horiz c₀.castSucc) (h₀.1.horiz c₁.succ) sw se

/-- The vertical train argument on an `n × m` lattice: moving a vertical cross vertex
`WV (J c₁) (J c₀)` from the bottom boundary of adjacent columns `(c₀, c₁)` to the top boundary
swaps the column spectral parameters `J c₀` and `J c₁` while summing over internal states. -/
theorem vertical_train_argument {α : Type*} {β : Type*} {R : Type*} [CommSemiring R]
    (W : Weights α β R) (WV : VCrossWeights β R) (vyb : VerticalYangBaxter W WV)
    {n m : ℕ} (bc : BoundaryCondition n m) (I : Fin n → α) (J : Fin m → β)
    {j : ℕ} (hj : j + 1 < m) :
    let c₀ : Fin m := ⟨j, by omega⟩
    let c₁ : Fin m := ⟨j + 1, hj⟩
    ∑ v₀ : Bool, ∑ v₁ : Bool,
      partitionFunction W I (swapCols c₀ c₁ J)
        { bc with bottom := setTwoCols bc.bottom c₀ c₁ v₀ v₁ } *
      WV.evalOpt (J c₁) (J c₀) v₀ v₁ (bc.bottom c₀) (bc.bottom c₁) =
    ∑ v₀ : Bool, ∑ v₁ : Bool,
      WV.evalOpt (J c₁) (J c₀) (bc.top c₀) (bc.top c₁) v₀ v₁ *
        partitionFunction W I J
          { bc with top := setTwoCols bc.top c₀ c₁ v₀ v₁ } := by
  intro c₀ c₁
  have hcne : c₀ ≠ c₁ := by simp [c₀, c₁, Fin.ext_iff]
  induction n with
  | zero =>
    simp only [partitionFunction_zero_rows]
    by_cases hother : ∀ c : Fin m, c ≠ c₀ → c ≠ c₁ → bc.top c = bc.bottom c
    · have hl : ∀ v₀ v₁ : Bool,
          (bc.top = setTwoCols bc.bottom c₀ c₁ v₀ v₁) ↔ (v₀ = bc.top c₀ ∧ v₁ = bc.top c₁) := by
        intro v₀ v₁; constructor
        · intro heq
          have h0 := congrFun heq c₀; have h1 := congrFun heq c₁
          simp only [setTwoCols_apply, Function.update_apply, hcne, ↓reduceIte] at h0 h1
          exact ⟨h0.symm, h1.symm⟩
        · rintro ⟨rfl, rfl⟩; ext c; simp only [setTwoCols_apply, Function.update_apply]
          split_ifs with h1 h2 <;> simp_all [hother c]
      have hr : ∀ v₀ v₁ : Bool,
          (setTwoCols bc.top c₀ c₁ v₀ v₁ = bc.bottom) ↔
            (v₀ = bc.bottom c₀ ∧ v₁ = bc.bottom c₁) := by
        intro v₀ v₁; constructor
        · intro heq
          have h0 := congrFun heq c₀; have h1 := congrFun heq c₁
          simp only [setTwoCols_apply, Function.update_apply, hcne, ↓reduceIte] at h0 h1
          exact ⟨h0, h1⟩
        · rintro ⟨rfl, rfl⟩; ext c; simp only [setTwoCols_apply, Function.update_apply]
          split_ifs with h1 h2 <;> simp_all [hother c]
      simp_rw [hl, hr, Fintype.sum_bool]
      rcases bc.top c₀ with _ | _ <;> rcases bc.top c₁ with _ | _ <;>
        rcases bc.bottom c₀ with _ | _ <;> rcases bc.bottom c₁ with _ | _ <;> simp
    · have hl : ∀ v₀ v₁ : Bool, bc.top ≠ setTwoCols bc.bottom c₀ c₁ v₀ v₁ := fun v₀ v₁ heq ↦
        hother fun c hc0 hc1 ↦ by
          have h := congrFun heq c
          simp only [setTwoCols_apply, Function.update_apply, hc1, hc0, ↓reduceIte] at h; exact h
      have hr : ∀ v₀ v₁ : Bool,
          setTwoCols bc.top c₀ c₁ v₀ v₁ ≠ bc.bottom := fun v₀ v₁ heq ↦
        hother fun c hc0 hc1 ↦ by
          have h := congrFun heq c
          simp only [setTwoCols_apply, Function.update_apply, hc1, hc0, ↓reduceIte] at h; exact h
      simp [hl, hr]
  | succ n ih =>
    simp_rw [partitionFunction_succ_rows]
    let I' : Fin n → α := fun r ↦ I r.castSucc
    let x : α := I (Fin.last n)
    let l : Bool := bc.left (Fin.last n)
    let r : Bool := bc.right (Fin.last n)
    have hlhs :
        (∑ v₀ : Bool, ∑ v₁ : Bool,
          (∑ mid : Fin m → Bool,
            partitionFunction W I' (swapCols c₀ c₁ J)
              (restrictRows { bc with bottom := setTwoCols bc.bottom c₀ c₁ v₀ v₁ } mid) *
            ∑ h : RowHoriz m l r,
              rowWeightOpt W x (swapCols c₀ c₁ J) mid (setTwoCols bc.bottom c₀ c₁ v₀ v₁) h) *
          WV.evalOpt (J c₁) (J c₀) v₀ v₁ (bc.bottom c₀) (bc.bottom c₁)) =
        ∑ mid : Fin m → Bool,
          partitionFunction W I' (swapCols c₀ c₁ J) (restrictRows bc mid) *
          (∑ v₀ : Bool, ∑ v₁ : Bool, ∑ h : RowHoriz m l r,
            rowWeightOpt W x (swapCols c₀ c₁ J) mid (setTwoCols bc.bottom c₀ c₁ v₀ v₁) h *
              WV.evalOpt (J c₁) (J c₀) v₀ v₁ (bc.bottom c₀) (bc.bottom c₁)) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_congr rfl (fun _ _ ↦ Finset.sum_comm), Finset.sum_comm]
      refine Finset.sum_congr rfl fun mid _ ↦ ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rfl
    rw [hlhs]
    have hstep_mid :
        (∑ mid : Fin m → Bool,
          partitionFunction W I' (swapCols c₀ c₁ J) (restrictRows bc mid) *
          (∑ v₀ : Bool, ∑ v₁ : Bool, ∑ h : RowHoriz m l r,
            rowWeightOpt W x (swapCols c₀ c₁ J) mid (setTwoCols bc.bottom c₀ c₁ v₀ v₁) h *
              WV.evalOpt (J c₁) (J c₀) v₀ v₁ (bc.bottom c₀) (bc.bottom c₁))) =
        ∑ mid : Fin m → Bool,
          partitionFunction W I' (swapCols c₀ c₁ J) (restrictRows bc mid) *
          (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ h : RowHoriz m l r,
            WV.evalOpt (J c₁) (J c₀) (mid c₀) (mid c₁) b₀ b₁ *
              rowWeightOpt W x J (setTwoCols mid c₀ c₁ b₀ b₁)
                (setTwoCols bc.bottom c₀ c₁ (bc.bottom c₀) (bc.bottom c₁)) h) := by
      refine Finset.sum_congr rfl fun mid _ ↦ ?_
      congr 1
      have hstep :=
        rowWeightOpt_step W WV vyb x J hj mid bc.bottom l r (bc.bottom c₀) (bc.bottom c₁)
      dsimp only at hstep; exact hstep
    rw [hstep_mid]
    let twoColEquiv : ((Fin m → Bool) × Bool × Bool) ≃ ((Fin m → Bool) × Bool × Bool) :=
      { toFun := fun p ↦ (setTwoCols p.1 c₀ c₁ p.2.1 p.2.2, p.1 c₀, p.1 c₁)
        invFun := fun p ↦ (setTwoCols p.1 c₀ c₁ p.2.1 p.2.2, p.1 c₀, p.1 c₁)
        left_inv := fun p ↦ by
          rcases p with ⟨f, b₀, b₁⟩; ext c
          · simp only [setTwoCols_apply, Function.update_apply]; split_ifs with h1 h2 <;> simp_all
          · simp [hcne]
          · simp
        right_inv := fun p ↦ by
          rcases p with ⟨f, b₀, b₁⟩; ext c
          · simp only [setTwoCols_apply, Function.update_apply]; split_ifs with h1 h2 <;> simp_all
          · simp [hcne]
          · simp }
    have hreindex :
        (∑ mid : Fin m → Bool,
          partitionFunction W I' (swapCols c₀ c₁ J) (restrictRows bc mid) *
          (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ h : RowHoriz m l r,
            WV.evalOpt (J c₁) (J c₀) (mid c₀) (mid c₁) b₀ b₁ *
              rowWeightOpt W x J (setTwoCols mid c₀ c₁ b₀ b₁)
                (setTwoCols bc.bottom c₀ c₁ (bc.bottom c₀) (bc.bottom c₁)) h)) =
        ∑ mid : Fin m → Bool,
          (∑ v₀ : Bool, ∑ v₁ : Bool,
            partitionFunction W I' (swapCols c₀ c₁ J)
              { restrictRows bc mid with bottom := setTwoCols mid c₀ c₁ v₀ v₁ } *
            WV.evalOpt (J c₁) (J c₀) v₀ v₁ (mid c₀) (mid c₁)) *
          ∑ h : RowHoriz m l r,
            rowWeightOpt W x J mid
              (setTwoCols bc.bottom c₀ c₁ (bc.bottom c₀) (bc.bottom c₁)) h := by
      have h2 := twoColEquiv.sum_comp (fun p : (Fin m → Bool) × Bool × Bool ↦
        partitionFunction W I' (swapCols c₀ c₁ J)
          { restrictRows bc p.1 with bottom := setTwoCols p.1 c₀ c₁ p.2.1 p.2.2 } *
          WV.evalOpt (J c₁) (J c₀) p.2.1 p.2.2 (p.1 c₀) (p.1 c₁) *
          ∑ h : RowHoriz m l r,
            rowWeightOpt W x J p.1
              (setTwoCols bc.bottom c₀ c₁ (bc.bottom c₀) (bc.bottom c₁)) h)
      have hlhs_prod :
          (∑ mid : Fin m → Bool,
            partitionFunction W I' (swapCols c₀ c₁ J) (restrictRows bc mid) *
            (∑ b₀ : Bool, ∑ b₁ : Bool, ∑ h : RowHoriz m l r,
              WV.evalOpt (J c₁) (J c₀) (mid c₀) (mid c₁) b₀ b₁ *
                rowWeightOpt W x J (setTwoCols mid c₀ c₁ b₀ b₁)
                  (setTwoCols bc.bottom c₀ c₁ (bc.bottom c₀) (bc.bottom c₁)) h)) =
          ∑ p : (Fin m → Bool) × Bool × Bool,
            partitionFunction W I' (swapCols c₀ c₁ J) (restrictRows bc p.1) *
              (WV.evalOpt (J c₁) (J c₀) (p.1 c₀) (p.1 c₁) p.2.1 p.2.2 *
                ∑ h : RowHoriz m l r,
                  rowWeightOpt W x J (setTwoCols p.1 c₀ c₁ p.2.1 p.2.2)
                    (setTwoCols bc.bottom c₀ c₁ (bc.bottom c₀) (bc.bottom c₁)) h) := by
        simp only [Fintype.sum_prod_type, Finset.mul_sum]
      have hrhs_prod :
          (∑ mid : Fin m → Bool,
            (∑ v₀ : Bool, ∑ v₁ : Bool,
              partitionFunction W I' (swapCols c₀ c₁ J)
                { restrictRows bc mid with bottom := setTwoCols mid c₀ c₁ v₀ v₁ } *
              WV.evalOpt (J c₁) (J c₀) v₀ v₁ (mid c₀) (mid c₁)) *
            ∑ h : RowHoriz m l r,
              rowWeightOpt W x J mid
                (setTwoCols bc.bottom c₀ c₁ (bc.bottom c₀) (bc.bottom c₁)) h) =
          ∑ p : (Fin m → Bool) × Bool × Bool,
            partitionFunction W I' (swapCols c₀ c₁ J)
              { restrictRows bc p.1 with bottom := setTwoCols p.1 c₀ c₁ p.2.1 p.2.2 } *
            WV.evalOpt (J c₁) (J c₀) p.2.1 p.2.2 (p.1 c₀) (p.1 c₁) *
            ∑ h : RowHoriz m l r,
              rowWeightOpt W x J p.1
                (setTwoCols bc.bottom c₀ c₁ (bc.bottom c₀) (bc.bottom c₁)) h := by
        simp only [Fintype.sum_prod_type, Finset.sum_mul]
      have hleft :
          (∑ p : (Fin m → Bool) × Bool × Bool,
            partitionFunction W I' (swapCols c₀ c₁ J) (restrictRows bc p.1) *
              (WV.evalOpt (J c₁) (J c₀) (p.1 c₀) (p.1 c₁) p.2.1 p.2.2 *
                ∑ h : RowHoriz m l r,
                  rowWeightOpt W x J (setTwoCols p.1 c₀ c₁ p.2.1 p.2.2)
                    (setTwoCols bc.bottom c₀ c₁ (bc.bottom c₀) (bc.bottom c₁)) h)) =
          ∑ p : (Fin m → Bool) × Bool × Bool,
            partitionFunction W I' (swapCols c₀ c₁ J)
              { restrictRows bc (twoColEquiv p).1 with
                bottom :=
                  setTwoCols (twoColEquiv p).1 c₀ c₁ (twoColEquiv p).2.1 (twoColEquiv p).2.2 } *
            WV.evalOpt (J c₁) (J c₀) (twoColEquiv p).2.1 (twoColEquiv p).2.2
              ((twoColEquiv p).1 c₀) ((twoColEquiv p).1 c₁) *
            ∑ h : RowHoriz m l r,
              rowWeightOpt W x J (twoColEquiv p).1
                (setTwoCols bc.bottom c₀ c₁ (bc.bottom c₀) (bc.bottom c₁)) h := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hback : setTwoCols (twoColEquiv p).1 c₀ c₁ (twoColEquiv p).2.1 (twoColEquiv p).2.2 =
            p.1 := congrArg Prod.fst (twoColEquiv.left_inv p)
        rw [hback]
        simp only [twoColEquiv, Equiv.coe_fn_mk, restrictRows, setTwoCols_apply,
          Function.update_apply, hcne, ↓reduceIte, mul_assoc]
      rw [hlhs_prod, hrhs_prod, hleft, h2]
    rw [hreindex]
    have hih_mid : ∀ mid : Fin m → Bool,
        (∑ v₀ : Bool, ∑ v₁ : Bool,
          partitionFunction W I' (swapCols c₀ c₁ J)
            { restrictRows bc mid with bottom := setTwoCols mid c₀ c₁ v₀ v₁ } *
          WV.evalOpt (J c₁) (J c₀) v₀ v₁ (mid c₀) (mid c₁)) =
        ∑ i₃ : Bool, ∑ j₃ : Bool,
          WV.evalOpt (J c₁) (J c₀) (bc.top c₀) (bc.top c₁) i₃ j₃ *
            partitionFunction W I' J
              (restrictRows
                { bc with top := setTwoCols bc.top c₀ c₁ i₃ j₃ } mid) := by
      intro mid
      have hmid_self : setTwoCols mid c₀ c₁ (mid c₀) (mid c₁) = mid := by
        ext c
        simp only [setTwoCols_apply, Function.update_apply]
        split_ifs with h1 h2 <;> simp_all
      simpa only [restrictRows, hmid_self] using ih (restrictRows bc mid) I'
    have hbot_self : setTwoCols bc.bottom c₀ c₁ (bc.bottom c₀) (bc.bottom c₁) = bc.bottom := by
      ext c
      simp only [setTwoCols_apply, Function.update_apply]
      split_ifs with h1 h2 <;> simp_all
    simp_rw [hih_mid, hbot_self, Finset.sum_mul]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₃ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₃ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun mid _ ↦ mul_assoc _ _ _

/-- Empty-bottom specialization of `vertical_train_argument`: when `bc.bottom c₀ = false` and
`bc.bottom c₁ = false`, the bottom-attached cross vertex reduces to a single `WV.a₁ (J c₁) (J c₀)`
factor. -/
theorem vertical_train_argument_emptyBottom {α : Type*} {β : Type*} {R : Type*} [CommSemiring R]
    (W : Weights α β R) (WV : VCrossWeights β R) (vyb : VerticalYangBaxter W WV)
    {n m : ℕ} (bc : BoundaryCondition n m) (I : Fin n → α) (J : Fin m → β)
    {j : ℕ} (hj : j + 1 < m)
    (hb₀ : bc.bottom ⟨j, by omega⟩ = false) (hb₁ : bc.bottom ⟨j + 1, hj⟩ = false) :
    let c₀ : Fin m := ⟨j, by omega⟩
    let c₁ : Fin m := ⟨j + 1, hj⟩
    partitionFunction W I (swapCols c₀ c₁ J) bc * WV.a₁ (J c₁) (J c₀) =
      ∑ v₀ : Bool, ∑ v₁ : Bool,
        WV.evalOpt (J c₁) (J c₀) (bc.top c₀) (bc.top c₁) v₀ v₁ *
          partitionFunction W I J { bc with top := setTwoCols bc.top c₀ c₁ v₀ v₁ } := by
  intro c₀ c₁
  have hb₀' : bc.bottom c₀ = false := hb₀
  have hb₁' : bc.bottom c₁ = false := hb₁
  have htr :
      (∑ v₀ : Bool, ∑ v₁ : Bool,
        partitionFunction W I (swapCols c₀ c₁ J)
          { bc with bottom := setTwoCols bc.bottom c₀ c₁ v₀ v₁ } *
        WV.evalOpt (J c₁) (J c₀) v₀ v₁ (bc.bottom c₀) (bc.bottom c₁)) =
      ∑ v₀ : Bool, ∑ v₁ : Bool,
        WV.evalOpt (J c₁) (J c₀) (bc.top c₀) (bc.top c₁) v₀ v₁ *
          partitionFunction W I J { bc with top := setTwoCols bc.top c₀ c₁ v₀ v₁ } :=
    vertical_train_argument W WV vyb bc I J hj
  have hset00 : ({ bc with bottom := setTwoCols bc.bottom c₀ c₁ false false } :
      BoundaryCondition n m) = bc := by
    ext r <;> simp only [setTwoCols_apply, Function.update_apply]
    split_ifs with h1 h2
    · subst h1; exact hb₁'.symm
    · subst h2; exact hb₀'.symm
    · rfl
  conv at htr =>
    lhs
    simp only [Fintype.sum_bool, hb₀', hb₁', VCrossWeights.evalOpt_def,
      vCrossVertexTypeOfEdges_def, VCrossWeights.eval_def, mul_zero, zero_add]
  rw [hset00] at htr
  exact htr

end Combinatorics.SixVertex
