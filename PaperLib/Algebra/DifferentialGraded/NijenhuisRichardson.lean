module

public import PaperLib.Algebra.DifferentialGraded.Lie
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.Algebra.Ring.NegOnePow
public import TauCeti.LinearAlgebra.Alternating.Curry

/-!
# Nijenhuis–Richardson Bracket on Alternating Multilinear Maps

`(p, q)`-shuffles on `Fin (p + q)` and the Nijenhuis–Richardson pre-Lie diamond product and graded
Lie bracket on `⨁ n : ℕ, (V [⋀^Fin n]→ₗ[R] V)` over any commutative ring `R` (Nijenhuis &
Richardson, *J. Math. Mech.* **17** (1967), 89–105).

## Main declarations

- `Equiv.Perm.IsAddShuffle`, `Equiv.Perm.addShuffles`, `Equiv.Perm.addShuffles_succ_succ`,
  `Equiv.Perm.card_addShuffles`: `(p, q)`-shuffles on `Fin (p + q)` and signed Pascal splitting.
- `AlternatingMap.nrDiamond`, `AlternatingMap.curryLeft_nrDiamond`,
  `AlternatingMap.nrDiamond_succ_apply`, `AlternatingMap.nrDiamond_self_eq_zero_iff`.
- `AlternatingMap.NRCochain`, `AlternatingMap.nrGrading`, `AlternatingMap.nrTotalDiamond`,
  `AlternatingMap.nrTotalDiamond_preLie`, `AlternatingMap.nrBracket`,
  `AlternatingMap.isGradedLieAlgebra_nrBracket`,
  `AlternatingMap.isDGLieAlgebra_nrBracket_of_jacobi`.
- `AlternatingMap.matrixCommutatorAlt`, `AlternatingMap.nonJacobiSkewAlt`: separation witnesses.
-/

public section
open scoped DirectSum

/-! ### 1. `(p, q)`-Shuffles on `Fin (p + q)` and Pascal Decomposition -/

namespace Equiv.Perm

/-- A permutation `σ : Equiv.Perm (Fin (p + q))` is a **`(p, q)`-shuffle** if it is strictly
increasing on `Fin.castAdd q` and on `Fin.natAdd p`. -/
def IsAddShuffle (p q : ℕ) (σ : Equiv.Perm (Fin (p + q))) : Prop :=
  (∀ ⦃i j : Fin p⦄, i < j → σ (Fin.castAdd q i) < σ (Fin.castAdd q j)) ∧
    (∀ ⦃i j : Fin q⦄, i < j → σ (Fin.natAdd p i) < σ (Fin.natAdd p j))

theorem isAddShuffle_def (p q : ℕ) (σ : Equiv.Perm (Fin (p + q))) :
    IsAddShuffle p q σ = ((∀ ⦃i j : Fin p⦄, i < j → σ (Fin.castAdd q i) < σ (Fin.castAdd q j)) ∧
      (∀ ⦃i j : Fin q⦄, i < j → σ (Fin.natAdd p i) < σ (Fin.natAdd p j))) := by rfl

theorem isAddShuffle_iff {p q : ℕ} {σ : Equiv.Perm (Fin (p + q))} :
    IsAddShuffle p q σ ↔ (∀ ⦃i j : Fin p⦄, i < j → σ (Fin.castAdd q i) < σ (Fin.castAdd q j)) ∧
      (∀ ⦃i j : Fin q⦄, i < j → σ (Fin.natAdd p i) < σ (Fin.natAdd p j)) := by rfl

/-- Computable decidability of `Equiv.Perm.IsAddShuffle`. -/
instance instDecidablePredIsAddShuffle (p q : ℕ) : DecidablePred (IsAddShuffle p q) := fun _ ↦
  decidable_of_iff _ isAddShuffle_iff.symm

/-- The finite set of `(p, q)`-shuffles inside `Equiv.Perm (Fin (p + q))`. -/
def addShuffles (p q : ℕ) : Finset (Equiv.Perm (Fin (p + q))) :=
  Finset.univ.filter (IsAddShuffle p q)

theorem addShuffles_def (p q : ℕ) : addShuffles p q = Finset.univ.filter (IsAddShuffle p q) := by
  rfl

@[simp, grind =] theorem mem_addShuffles_iff {p q : ℕ} {σ : Equiv.Perm (Fin (p + q))} :
    σ ∈ addShuffles p q ↔ IsAddShuffle p q σ := by simp [addShuffles_def]

private lemma eq_one_of_strictMono_fin {n : ℕ} {σ : Equiv.Perm (Fin n)} (h : StrictMono σ) :
    σ = 1 := Equiv.ext fun i ↦ congrArg (· i)
  (Subsingleton.elim (h.orderIsoOfSurjective σ σ.surjective) (OrderIso.refl (Fin n)))

@[simp] theorem addShuffles_zero_left (q : ℕ) : addShuffles 0 q = {1} := by
  ext σ; simp only [mem_addShuffles_iff, isAddShuffle_iff, Finset.mem_singleton]
  refine ⟨fun h ↦ eq_one_of_strictMono_fin fun i j hij ↦ ?_,
    fun h ↦ h ▸ ⟨fun i ↦ i.elim0, fun _ _ hlt ↦ Nat.add_lt_add_left hlt 0⟩⟩
  have hlt := h.2 (show (⟨i.val, by omega⟩ : Fin q) < ⟨j.val, by omega⟩ from hij)
  rwa [show Fin.natAdd 0 (⟨i.val, by omega⟩ : Fin q) = i from Fin.ext (Nat.zero_add i.val),
    show Fin.natAdd 0 (⟨j.val, by omega⟩ : Fin q) = j from Fin.ext (Nat.zero_add j.val)] at hlt

@[simp] theorem addShuffles_zero_right (p : ℕ) : addShuffles p 0 = {1} := by
  ext σ; simp only [mem_addShuffles_iff, isAddShuffle_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ eq_one_of_strictMono_fin fun _ _ hij ↦ h.1 hij,
    fun h ↦ h ▸ ⟨fun _ _ hlt ↦ hlt, fun i ↦ i.elim0⟩⟩

/-- Left Pascal embedding fixing `0 = Fin.castAdd (q + 1) 0` and shifting `τ` by `1`. -/
def addShuffleLeft {p q : ℕ} :
    Equiv.Perm (Fin (p + (q + 1))) ↪ Equiv.Perm (Fin ((p + 1) + (q + 1))) where
  toFun τ := Equiv.Perm.decomposeFin.symm (0, (finCongr (Nat.succ_add p q).symm).permCongr τ)
  inj' _ _ h := (finCongr (Nat.succ_add p q).symm).permCongr.injective
    (Prod.mk.inj (Equiv.Perm.decomposeFin.symm.injective h)).2

theorem addShuffleLeft_def {p q : ℕ} (τ : Equiv.Perm (Fin (p + (q + 1)))) : addShuffleLeft τ =
    Equiv.Perm.decomposeFin.symm (0, (finCongr (Nat.succ_add p q).symm).permCongr τ) := by rfl

@[simp, grind =] theorem addShuffleLeft_castAdd_zero {p q : ℕ}
    (τ : Equiv.Perm (Fin (p + (q + 1)))) : addShuffleLeft τ (Fin.castAdd (q + 1) 0) = 0 := by
  change addShuffleLeft τ 0 = 0; rw [addShuffleLeft_def, Equiv.Perm.decomposeFin_symm_apply_zero]

@[simp, grind =] theorem addShuffleLeft_castAdd_succ {p q : ℕ}
    (τ : Equiv.Perm (Fin (p + (q + 1)))) (i : Fin p) :
    addShuffleLeft τ (Fin.castAdd (q + 1) i.succ) =
      (finCongr (Nat.succ_add p q).symm (τ (Fin.castAdd (q + 1) i))).succ := by
  have hs : (Fin.castAdd (q + 1) i.succ : Fin ((p + 1) + (q + 1))) =
      (finCongr (Nat.succ_add p q).symm (Fin.castAdd (q + 1) i)).succ := by ext; rfl
  rw [hs, addShuffleLeft_def, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self,
    Equiv.refl_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]

@[simp, grind =] theorem addShuffleLeft_natAdd {p q : ℕ}
    (τ : Equiv.Perm (Fin (p + (q + 1)))) (j : Fin (q + 1)) :
    addShuffleLeft τ (Fin.natAdd (p + 1) j) =
      (finCongr (Nat.succ_add p q).symm (τ (Fin.natAdd p j))).succ := by
  have hs : (Fin.natAdd (p + 1) j : Fin ((p + 1) + (q + 1))) =
      (finCongr (Nat.succ_add p q).symm (Fin.natAdd p j)).succ := by ext; simp [Nat.succ_add]
  rw [hs, addShuffleLeft_def, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self,
    Equiv.refl_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]

@[simp, grind =] theorem sign_addShuffleLeft {p q : ℕ} (τ : Equiv.Perm (Fin (p + (q + 1)))) :
    Equiv.Perm.sign (addShuffleLeft τ) = Equiv.Perm.sign τ := by
  simp [addShuffleLeft_def, Equiv.Perm.decomposeFin.symm_sign]

/-- Right Pascal embedding sending `Fin.natAdd (p + 1) 0` to `0` and shifting `τ` by `1`. -/
def addShuffleRight {p q : ℕ} :
    Equiv.Perm (Fin ((p + 1) + q)) ↪ Equiv.Perm (Fin ((p + 1) + (q + 1))) where
  toFun τ := Equiv.Perm.decomposeFin.symm (0, τ) *
    (Fin.natAdd (p + 1) (0 : Fin (q + 1))).cycleRange
  inj' _ _ h := (Prod.mk.inj (Equiv.Perm.decomposeFin.symm.injective (mul_right_cancel h))).2

theorem addShuffleRight_def {p q : ℕ} (τ : Equiv.Perm (Fin ((p + 1) + q))) : addShuffleRight τ =
    Equiv.Perm.decomposeFin.symm (0, τ) *
      (Fin.natAdd (p + 1) (0 : Fin (q + 1))).cycleRange := by rfl

@[simp, grind =] theorem addShuffleRight_natAdd_zero {p q : ℕ}
    (τ : Equiv.Perm (Fin ((p + 1) + q))) : addShuffleRight τ (Fin.natAdd (p + 1) 0) = 0 := by
  rw [addShuffleRight_def, Equiv.Perm.mul_apply, Fin.cycleRange_self,
    Equiv.Perm.decomposeFin_symm_apply_zero]

@[simp, grind =] theorem addShuffleRight_castAdd {p q : ℕ}
    (τ : Equiv.Perm (Fin ((p + 1) + q))) (i : Fin (p + 1)) :
    addShuffleRight τ (Fin.castAdd (q + 1) i) = (τ (Fin.castAdd q i)).succ := by
  have hc : (Fin.natAdd (p + 1) (0 : Fin (q + 1))).cycleRange (Fin.castAdd (q + 1) i) =
      (Fin.castAdd q i).succ := by
    ext; rw [Fin.coe_cycleRange_of_lt (by change i.val < p + 1 + 0; omega)]; rfl
  rw [addShuffleRight_def, Equiv.Perm.mul_apply, hc, Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.swap_self, Equiv.refl_apply]

@[simp, grind =] theorem addShuffleRight_natAdd_succ {p q : ℕ}
    (τ : Equiv.Perm (Fin ((p + 1) + q))) (j : Fin q) :
    addShuffleRight τ (Fin.natAdd (p + 1) j.succ) = (τ (Fin.natAdd (p + 1) j)).succ := by
  have hc : (Fin.natAdd (p + 1) (0 : Fin (q + 1))).cycleRange (Fin.natAdd (p + 1) j.succ) =
      (Fin.natAdd (p + 1) j).succ := by
    ext; rw [Fin.cycleRange_of_gt (by change p + 1 + 0 < p + 1 + (j.val + 1); omega)]; rfl
  rw [addShuffleRight_def, Equiv.Perm.mul_apply, hc, Equiv.Perm.decomposeFin_symm_apply_succ,
    Equiv.swap_self, Equiv.refl_apply]

@[simp, grind =] theorem sign_addShuffleRight {p q : ℕ} (τ : Equiv.Perm (Fin ((p + 1) + q))) :
    Equiv.Perm.sign (addShuffleRight τ) = (-1) ^ (p + 1) * Equiv.Perm.sign τ := by
  rw [addShuffleRight_def, map_mul, Equiv.Perm.decomposeFin.symm_sign, Fin.sign_cycleRange,
    mul_comm]; simp

/-- The left and right Pascal shuffle branches `addShuffleLeft` and `addShuffleRight` are
disjoint. -/
theorem disjoint_map_addShuffleLeft_addShuffleRight (p q : ℕ) :
    _root_.Disjoint ((addShuffles p (q + 1)).map addShuffleLeft)
      ((addShuffles (p + 1) q).map addShuffleRight) := by
  rw [Finset.disjoint_left]; intro σ hL hR
  obtain ⟨τ₁, _, rfl⟩ := Finset.mem_map.mp hL; obtain ⟨τ₂, _, hEq⟩ := Finset.mem_map.mp hR
  have h0 : addShuffleRight τ₂ (Fin.castAdd (q + 1) 0) = 0 := hEq ▸ addShuffleLeft_castAdd_zero τ₁
  rw [addShuffleRight_castAdd] at h0; exact Fin.succ_ne_zero _ h0

/-- **Pascal decomposition of `(p + 1, q + 1)`-shuffles** into left and right branches. -/
theorem addShuffles_succ_succ (p q : ℕ) : addShuffles (p + 1) (q + 1) =
    ((addShuffles p (q + 1)).map addShuffleLeft).disjUnion
      ((addShuffles (p + 1) q).map addShuffleRight)
      (disjoint_map_addShuffleLeft_addShuffleRight p q) := by
  ext σ; rw [Finset.mem_disjUnion, Finset.mem_map, Finset.mem_map, mem_addShuffles_iff]
  constructor
  · intro hσ; obtain ⟨hL, hR⟩ := isAddShuffle_iff.mp hσ
    rcases Fin.addCases (m := p + 1) (n := q + 1)
        (motive := fun x ↦ σ x = 0 → (∃ i : Fin (p + 1), σ (Fin.castAdd (q + 1) i) = 0) ∨
          ∃ j : Fin (q + 1), σ (Fin.natAdd (p + 1) j) = 0)
        (fun i hi ↦ Or.inl ⟨i, hi⟩) (fun j hj ↦ Or.inr ⟨j, hj⟩)
        (σ.symm 0) (σ.apply_symm_apply 0) with ⟨i, hi⟩ | ⟨j, hj⟩
    · obtain rfl : i = 0 := by
        by_contra hne; exact Fin.not_lt_zero _ (hi ▸ hL (Fin.pos_of_ne_zero hne))
      obtain ⟨⟨r, τ'⟩, hdec⟩ := Equiv.Perm.decomposeFin.symm.surjective σ
      obtain rfl : r = 0 := by
        simpa [Equiv.Perm.decomposeFin_symm_apply_zero, show σ 0 = 0 from hi] using
          congrArg (· 0) hdec
      let τ : Equiv.Perm (Fin (p + (q + 1))) := (finCongr (Nat.succ_add p q)).permCongr τ'
      have hστ : addShuffleLeft τ = σ := by
        rw [addShuffleLeft_def, show (finCongr (Nat.succ_add p q).symm).permCongr τ = τ' by
          ext k; simp [τ], hdec]
      refine Or.inl ⟨τ, mem_addShuffles_iff.mpr (isAddShuffle_iff.mpr ⟨fun a b hab ↦ ?_,
        fun a b hab ↦ ?_⟩), hστ⟩
      · have hlt := hστ ▸ hL (Fin.succ_lt_succ_iff.mpr hab)
        rw [addShuffleLeft_castAdd_succ, addShuffleLeft_castAdd_succ, Fin.succ_lt_succ_iff] at hlt
        simpa using hlt
      · have hlt := hστ ▸ hR hab
        rw [addShuffleLeft_natAdd, addShuffleLeft_natAdd, Fin.succ_lt_succ_iff] at hlt
        simpa using hlt
    · obtain rfl : j = 0 := by
        by_contra hne; exact Fin.not_lt_zero _ (hj ▸ hR (Fin.pos_of_ne_zero hne))
      let p₀ : Fin ((p + 1) + (q + 1)) := Fin.natAdd (p + 1) 0
      obtain ⟨⟨r, τ⟩, hdec⟩ := Equiv.Perm.decomposeFin.symm.surjective (σ * (p₀.cycleRange)⁻¹)
      obtain rfl : r = 0 := by
        have h0 : (σ * (p₀.cycleRange)⁻¹) 0 = 0 := by simp [p₀, Equiv.Perm.inv_def, hj]
        simpa [Equiv.Perm.decomposeFin_symm_apply_zero, h0] using congrArg (· 0) hdec
      have hστ : addShuffleRight τ = σ := by rw [addShuffleRight_def, hdec]; simp [p₀, mul_assoc]
      refine Or.inr ⟨τ, mem_addShuffles_iff.mpr (isAddShuffle_iff.mpr ⟨fun a b hab ↦ ?_,
        fun a b hab ↦ ?_⟩), hστ⟩
      · have hlt := hστ ▸ hL hab
        rwa [addShuffleRight_castAdd, addShuffleRight_castAdd, Fin.succ_lt_succ_iff] at hlt
      · have hlt := hστ ▸ hR (Fin.succ_lt_succ_iff.mpr hab)
        rwa [addShuffleRight_natAdd_succ, addShuffleRight_natAdd_succ,
          Fin.succ_lt_succ_iff] at hlt
  · rintro (⟨τ, hτ, rfl⟩ | ⟨τ, hτ, rfl⟩) <;> rw [isAddShuffle_iff] <;>
      obtain ⟨hL, hR⟩ := isAddShuffle_iff.mp (mem_addShuffles_iff.mp hτ)
    · refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
      · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt hij)
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · rw [addShuffleLeft_castAdd_zero, addShuffleLeft_castAdd_succ]; exact Fin.succ_pos _
        · rw [addShuffleLeft_castAdd_succ, addShuffleLeft_castAdd_succ, Fin.succ_lt_succ_iff]
          simpa using hL (Fin.succ_lt_succ_iff.mp hij)
      · rw [addShuffleLeft_natAdd, addShuffleLeft_natAdd, Fin.succ_lt_succ_iff]
        simpa using hR hij
    · refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
      · rw [addShuffleRight_castAdd, addShuffleRight_castAdd, Fin.succ_lt_succ_iff]; exact hL hij
      · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr (Fin.ne_zero_of_lt hij)
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
        · rw [addShuffleRight_natAdd_zero, addShuffleRight_natAdd_succ]; exact Fin.succ_pos _
        · rw [addShuffleRight_natAdd_succ, addShuffleRight_natAdd_succ, Fin.succ_lt_succ_iff]
          exact hR (Fin.succ_lt_succ_iff.mp hij)

/-- The number of `(p, q)`-shuffles is `(p + q).choose p`. -/
theorem card_addShuffles (p q : ℕ) : (addShuffles p q).card = (p + q).choose p := by
  induction p generalizing q with
  | zero => simp
  | succ p ih =>
    induction q with
    | zero => simp
    | succ q ihq =>
      rw [addShuffles_succ_succ, Finset.card_disjUnion, Finset.card_map, Finset.card_map,
        ih (q + 1), ihq, show (p + 1) + (q + 1) = (p + q + 1) + 1 by omega, Nat.choose_succ_succ,
        show p + (q + 1) = p + q + 1 by omega, show (p + 1) + q = p + q + 1 by omega]

end Equiv.Perm

/-! ### 2. Nijenhuis–Richardson Diamond Product on Alternating Maps -/

namespace AlternatingMap
universe u v

private def nrStepFam {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V] {k : ℕ}
    (prev : ∀ (m' n : ℕ), n + m' = k →
      (V [⋀^Fin (m' + 1)]→ₗ[R] V) →ₗ[R] (V [⋀^Fin n]→ₗ[R] V) →ₗ[R] (V [⋀^Fin k]→ₗ[R] V))
    (m' n : ℕ) (h : n + m' = k + 1) :
    (V [⋀^Fin (m' + 1)]→ₗ[R] V) →ₗ[R] (V [⋀^Fin n]→ₗ[R] V) →ₗ[R] V →ₗ[R] (V [⋀^Fin k]→ₗ[R] V) :=
  (match n, h with
    | 0, _ => 0
    | n' + 1, h => LinearMap.mk₂ R (fun f g ↦ (prev m' n' (by omega) f).comp g.curryLeft)
        (by intros; ext; simp) (by intros; ext; simp)
        (by intros; ext; simp) (by intros; ext; simp)) +
  (match m', h with
    | 0, _ => 0
    | m'' + 1, h => (((n : ℤ) - 1).negOnePow : ℤˣ) •
        LinearMap.mk₂ R (fun f g ↦ (prev m'' n (by omega)).flip g ∘ₗ f.curryLeft)
          (by intros; ext; simp) (by intros; ext; simp)
          (by intros; ext; simp) (by intros; ext; simp))

private structure NRDiamondStep (R : Type u) (V : Type v) [CommRing R] [AddCommGroup V]
    [Module R V] (k : ℕ) where
  prev : ∀ (m' n : ℕ), n + m' = k →
    (V [⋀^Fin (m' + 1)]→ₗ[R] V) →ₗ[R] (V [⋀^Fin n]→ₗ[R] V) →ₗ[R] (V [⋀^Fin k]→ₗ[R] V)
  curr : ∀ (m' n : ℕ), n + m' = k + 1 →
    (V [⋀^Fin (m' + 1)]→ₗ[R] V) →ₗ[R] (V [⋀^Fin n]→ₗ[R] V) →ₗ[R] (V [⋀^Fin (k + 1)]→ₗ[R] V)
  curry_curr : ∀ (m' n : ℕ) (h : n + m' = k + 1) (f : V [⋀^Fin (m' + 1)]→ₗ[R] V)
    (g : V [⋀^Fin n]→ₗ[R] V), (curr m' n h f g).curryLeft = nrStepFam prev m' n h f g

section Diamond
variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]

private def constZeroLinear : V →ₗ[R] (V [⋀^Fin 0]→ₗ[R] V) :=
  { toFun v := constOfIsEmpty R V (Fin 0) v, map_add' _ _ := by ext; rfl,
    map_smul' _ _ := by ext; rfl }

private def ofSubsingletonZeroLinear : (V →ₗ[R] V) →ₗ[R] (V [⋀^Fin 1]→ₗ[R] V) :=
  { toFun L := ofSubsingleton R V V 0 L, map_add' _ _ := by ext; rfl,
    map_smul' _ _ := by ext; rfl }

private def evalZeroLinear : (V [⋀^Fin 0]→ₗ[R] V) →ₗ[R] V :=
  { toFun g := g ![], map_add' _ _ := rfl, map_smul' _ _ := rfl }

private def evalOneLinear : (V [⋀^Fin 1]→ₗ[R] V) →ₗ[R] (V →ₗ[R] V) :=
  (LinearMap.llcomp R V (V [⋀^Fin 0]→ₗ[R] V) V evalZeroLinear).comp curryLeftLinearMap

private def nrDiamondStepZero : NRDiamondStep R V 0 where
  prev m' n h := match m', n, h with
    | 0, 0, _ => LinearMap.mk₂ R (fun f g ↦ constZeroLinear (evalOneLinear f (evalZeroLinear g)))
        (by intros; ext; simp [map_add]) (by intros; ext; simp [map_smul])
        (by intros; ext; simp [map_add]) (by intros; ext; simp [map_smul])
  curr m' n h := match m', n, h with
    | 0, 1, _ => LinearMap.mk₂ R
        (fun f g ↦ ofSubsingletonZeroLinear ((evalOneLinear f).comp (evalOneLinear g)))
        (by intros; ext; simp [ofSubsingletonZeroLinear, map_add])
        (by intros; ext; simp [ofSubsingletonZeroLinear, map_smul])
        (by intros; ext; simp [ofSubsingletonZeroLinear, map_add])
        (by intros; ext; simp [ofSubsingletonZeroLinear, map_smul])
    | 1, 0, _ => LinearMap.mk₂ R (fun f g ↦ f.curryLeft (evalZeroLinear g))
        (by intros; ext; simp) (by intros; ext; simp)
        (by intros; ext; simp [map_add]) (by intros; ext; simp [map_smul])
  curry_curr m' n h f g := by
    match m', n, h with
    | 0, 1, _ =>
      ext x v; rw [Subsingleton.elim v ![]]
      simp [nrStepFam, ofSubsingletonZeroLinear, constZeroLinear, evalOneLinear, evalZeroLinear]
    | 1, 0, _ =>
      ext x v; rw [Subsingleton.elim v ![]]
      simpa [nrStepFam, constZeroLinear, evalOneLinear, evalZeroLinear] using
        congrArg (fun φ : V [⋀^Fin 0]→ₗ[R] V ↦ φ ![]) (f.curryLeft_curryLeft_eq_neg (g ![]) x)

private lemma nrStepFam_curryLeft_same {k : ℕ} (s : NRDiamondStep R V k) (m' n : ℕ)
    (h : n + m' = k + 2) (f : V [⋀^Fin (m' + 1)]→ₗ[R] V) (g : V [⋀^Fin n]→ₗ[R] V) (x : V) :
    (nrStepFam s.curr m' n h f g x).curryLeft x = 0 := by
  have hneg : ∀ {d : ℕ} (φ : V [⋀^Fin (d + 1)]→ₗ[R] V), (-φ).curryLeft x = -(φ.curryLeft x) :=
    fun _ ↦ by ext; simp
  have husmul : ∀ {d : ℕ} (u : ℤˣ) (φ : V [⋀^Fin (d + 1)]→ₗ[R] V),
      (u • φ).curryLeft x = u • (φ.curryLeft x) := fun u _ ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;> (ext; simp)
  cases n with
  | zero =>
    rcases m' with _ | _ | m''' <;> try omega
    simp [nrStepFam, hneg, s.curry_curr (m''' + 1) 0 (by omega), f.curryLeft_same]
  | succ n' =>
    cases m' with
    | zero =>
      rcases n' with _ | n'' <;> try omega
      simp [nrStepFam, s.curry_curr 0 (n'' + 1) (by omega), g.curryLeft_same]
    | succ m'' =>
      have h1 : (s.curr (m'' + 1) n' (by omega) f (g.curryLeft x)).curryLeft x =
          (((n' : ℤ) - 1).negOnePow : ℤˣ) •
            s.prev m'' n' (by omega) (f.curryLeft x) (g.curryLeft x) := by
        rcases n' with _ | n''
        · simp [s.curry_curr (m'' + 1) 0 (by omega), nrStepFam]
        · simp [s.curry_curr (m'' + 1) (n'' + 1) (by omega), nrStepFam, g.curryLeft_same]
      have h2 : (s.curr m'' (n' + 1) (by omega) (f.curryLeft x) g).curryLeft x =
          s.prev m'' n' (by omega) (f.curryLeft x) (g.curryLeft x) := by
        rcases m'' with _ | m'''
        · simp [s.curry_curr 0 (n' + 1) (by omega), nrStepFam]
        · simp [s.curry_curr (m''' + 1) (n' + 1) (by omega), nrStepFam, f.curryLeft_same]
      have hsign : (((n' : ℤ) - 1).negOnePow : ℤˣ) = -(((n' + 1 : ℕ) : ℤ) - 1).negOnePow :=
        Int.negOnePow_eq_neg_of_odd_sub ⟨-1, by omega⟩
      change (s.curr (m'' + 1) n' (by omega) f (g.curryLeft x) +
        (((n' + 1 : ℕ) : ℤ) - 1).negOnePow •
          s.curr m'' (n' + 1) (by omega) (f.curryLeft x) g).curryLeft x = 0
      rw [curryLeft_add, LinearMap.add_apply, husmul, h1, h2, hsign, Units.neg_smul,
        neg_add_cancel]

private def nrDiamondStep : ∀ k : ℕ, NRDiamondStep R V k
  | 0 => nrDiamondStepZero
  | k + 1 =>
    let s := nrDiamondStep k
    { prev := s.curr
      curr := fun m' n h ↦ LinearMap.mk₂ R (fun f g ↦
        uncurryLeft (nrStepFam s.curr m' n h f g) (nrStepFam_curryLeft_same s m' n h f g))
        (by intros; ext; simp) (by intros; ext; simp)
        (by intros; ext; simp) (by intros; ext; simp)
      curry_curr := fun _ _ _ _ _ ↦ curryLeft_uncurryLeft _ _ }

/-- The **Nijenhuis–Richardson diamond product** `nrDiamond f g` on alternating maps. -/
def nrDiamond {m n : ℕ} :
    (V [⋀^Fin m]→ₗ[R] V) →ₗ[R] (V [⋀^Fin n]→ₗ[R] V) →ₗ[R] (V [⋀^Fin (m + n - 1)]→ₗ[R] V) :=
  match m with
  | 0 => 0
  | m' + 1 => (nrDiamondStep ((m' + 1) + n - 1)).prev m' n (by omega)

theorem nrDiamond_zero_def (n : ℕ) :
    (nrDiamond : (V [⋀^Fin 0]→ₗ[R] V) →ₗ[R] (V [⋀^Fin n]→ₗ[R] V) →ₗ[R] _) = 0 := by rfl

@[simp, grind =] theorem nrDiamond_zero_left {n : ℕ} (f : V [⋀^Fin 0]→ₗ[R] V)
    (g : V [⋀^Fin n]→ₗ[R] V) : nrDiamond f g = 0 := by rfl

private lemma nrDiamondStep_prev_eq (k m' n : ℕ) (h : n + m' = k)
    (f : V [⋀^Fin (m' + 1)]→ₗ[R] V) (g : V [⋀^Fin n]→ₗ[R] V) :
    (nrDiamondStep k).prev m' n h f g = (nrDiamond f g).domDomCongr (finCongr (by omega)) := by
  obtain rfl : k = (m' + 1) + n - 1 := by omega
  rfl

/-- **Interior-product recurrence (`curryLeft`) for `nrDiamond`**. -/
theorem curryLeft_nrDiamond {m n : ℕ} (f : V [⋀^Fin (m + 2)]→ₗ[R] V)
    (g : V [⋀^Fin (n + 1)]→ₗ[R] V) (v : V) :
    ((nrDiamond f g).domDomCongr
        (finCongr (by omega : (m + 2) + (n + 1) - 1 = ((m + 1) + n) + 1))).curryLeft v =
      (nrDiamond f (g.curryLeft v)).domDomCongr (finCongr (by omega)) +
        ((n : ℤ).negOnePow : ℤˣ) • nrDiamond (f.curryLeft v) g := by
  have hstep := congrArg (· v) ((nrDiamondStep ((m + 1) + n)).curry_curr (m + 1) (n + 1)
    (by omega) f g)
  change ((nrDiamondStep (((m + 1) + n) + 1)).prev (m + 1) (n + 1) (by omega) f g).curryLeft v =
    _ at hstep
  rw [nrDiamondStep_prev_eq] at hstep; simpa [nrStepFam, nrDiamondStep_prev_eq] using hstep

/-- Left contraction identity for `nrDiamond` in the unary case `m = 1`. -/
theorem curryLeft_nrDiamond_one_left {n : ℕ} (f : V [⋀^Fin 1]→ₗ[R] V)
    (g : V [⋀^Fin (n + 1)]→ₗ[R] V) (v : V) :
    ((nrDiamond f g).domDomCongr (finCongr (by omega : 1 + (n + 1) - 1 = n + 1))).curryLeft v =
      (nrDiamond f (g.curryLeft v)).domDomCongr (finCongr (by omega)) := by
  have hstep := congrArg (· v) ((nrDiamondStep n).curry_curr 0 (n + 1) (by omega) f g)
  change ((nrDiamondStep (n + 1)).prev 0 (n + 1) (by omega) f g).curryLeft v = _ at hstep
  rw [nrDiamondStep_prev_eq] at hstep; simpa [nrStepFam, nrDiamondStep_prev_eq] using hstep

/-- Left contraction identity for `nrDiamond` when the right argument has arity `0`. -/
theorem curryLeft_nrDiamond_zero_right {m : ℕ} (f : V [⋀^Fin (m + 2)]→ₗ[R] V)
    (g : V [⋀^Fin 0]→ₗ[R] V) (v : V) :
    (nrDiamond f g).curryLeft v = -nrDiamond (f.curryLeft v) g := by
  have hstep := congrArg (· v) ((nrDiamondStep m).curry_curr (m + 1) 0 (by omega) f g)
  change ((nrDiamondStep (m + 1)).prev (m + 1) 0 (by omega) f g).curryLeft v = _ at hstep
  rw [nrDiamondStep_prev_eq] at hstep; simpa [nrStepFam, nrDiamondStep_prev_eq] using hstep

private lemma negOnePow_nat_eq_neg_pow_succ (n : ℕ) :
    ((n : ℤ).negOnePow : ℤˣ) = -((-1 : ℤˣ) ^ (n + 1)) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [show ((n + 1 : ℕ) : ℤ).negOnePow = -(n : ℤ).negOnePow by
      push_cast; exact Int.negOnePow_succ (n : ℤ), ih, pow_succ _ (n + 1), mul_neg_one, neg_neg]

/-- `(n, m)`-shuffle expansion of `nrDiamond f g` with reindexed input domain `Fin (n + m)`. -/
theorem nrDiamond_domDomCongr_succ_apply {m n : ℕ} (f : V [⋀^Fin (m + 1)]→ₗ[R] V)
    (g : V [⋀^Fin n]→ₗ[R] V) (w : Fin (n + m) → V) :
    (nrDiamond f g).domDomCongr (finCongr (by omega)) w =
      ∑ σ ∈ Equiv.Perm.addShuffles n m, Equiv.Perm.sign σ •
        f (Fin.cons (g fun i ↦ w (σ (Fin.castAdd m i))) (fun j ↦ w (σ (Fin.natAdd n j)))) := by
  induction m generalizing n with
  | zero =>
    induction n with
    | zero =>
      have hw : (fun i : Fin 0 ↦ w i) = ![] := Subsingleton.elim _ _
      have hcons : Fin.cons (g ![]) ![] = ![g ![]] := by ext i; fin_cases i; rfl
      simp [nrDiamond, nrDiamondStep, nrDiamondStepZero, constZeroLinear, evalOneLinear,
        evalZeroLinear, hw, hcons]
    | succ n' ihn =>
      have hlhs : (nrDiamond f g).domDomCongr (finCongr (by omega)) w =
          (nrDiamond f (g.curryLeft (w 0))).domDomCongr (finCongr (by omega)) (Fin.tail w) := by
        have hc := congrArg (· (Fin.tail w)) (curryLeft_nrDiamond_one_left f g (w 0))
        simp only [curryLeft_apply_apply, domDomCongr_apply] at hc ⊢
        exact (congrArg (nrDiamond f g) (by ext ⟨i, _⟩; cases i <;> rfl)).trans
          (hc.trans (congrArg (nrDiamond f (g.curryLeft (w 0))) (by ext; rfl)))
      rw [hlhs, ihn]; simp only [Equiv.Perm.addShuffles_zero_right, Finset.sum_singleton, map_one,
        one_smul, Equiv.Perm.coe_one, id_eq, curryLeft_apply_apply]
      rw [show Matrix.vecCons (w 0) (fun i : Fin n' ↦ Fin.tail w (Fin.castAdd 0 i)) =
          fun i : Fin (n' + 1) ↦ w (Fin.castAdd 0 i) by ext i; cases i using Fin.cases <;> rfl,
        Subsingleton.elim (fun j : Fin 0 ↦ Fin.tail w (Fin.natAdd n' j)) _]
  | succ m' ihm =>
    induction n with
    | zero =>
      have hlhs : (nrDiamond f g).domDomCongr (finCongr (by omega)) w =
          -((nrDiamond (f.curryLeft (w 0)) g).domDomCongr (finCongr (by omega))
            (fun j : Fin (0 + m') ↦ w ⟨j.val + 1, by omega⟩)) := by
        have hc := congrArg (· (fun j : Fin m' ↦ w ⟨j.val + 1, by omega⟩))
          (curryLeft_nrDiamond_zero_right f g (w 0))
        simp only [curryLeft_apply_apply, neg_apply, domDomCongr_apply] at hc ⊢
        exact (congrArg (nrDiamond f g) (by ext i; cases i using Fin.cases <;> rfl)).trans
          (hc.trans (congrArg Neg.neg (congrArg (nrDiamond (f.curryLeft (w 0)) g) (by ext; rfl))))
      rw [hlhs, ihm (f.curryLeft (w 0)) g]; simp only [Equiv.Perm.addShuffles_zero_left,
        Finset.sum_singleton, map_one, one_smul, Equiv.Perm.coe_one, id_eq]
      rw [Subsingleton.elim (fun i : Fin 0 ↦ w (Fin.castAdd (m' + 1) i))
          (fun i : Fin 0 ↦ w ⟨(Fin.castAdd m' i).val + 1, by omega⟩), curryLeft_apply_apply]
      set z := g fun i : Fin 0 ↦ w ⟨(Fin.castAdd m' i).val + 1, by omega⟩
      set u : Fin m' → V := fun j ↦ w ⟨(Fin.natAdd 0 j).val + 1, by omega⟩
      have hswap := f.map_swap (Matrix.vecCons (w 0) (Matrix.vecCons z u))
        (Fin.zero_ne_one : (0 : Fin (m' + 2)) ≠ 1)
      rw [Matrix.cons_cons_comp_swap_zero_one] at hswap
      have htail : (Fin.cons z (fun j : Fin (m' + 1) ↦ w (Fin.natAdd 0 j)) : Fin (m' + 2) → V) =
          Matrix.vecCons z (Matrix.vecCons (w 0) u) := by
        ext r; refine Fin.cases (by simp [Matrix.vecCons]) (fun j ↦ ?_) r
        exact Fin.cases (by simp [Matrix.vecCons, Fin.natAdd])
          (fun _ ↦ by simp [Matrix.vecCons, u, Fin.natAdd]) j
      rw [htail, show Fin.cons z u = Matrix.vecCons z u from rfl, ← hswap]
    | succ n' ihn =>
      have heq1 : (n' + 1) + m' = (m' + 1) + n' := by omega
      have hlhs : (nrDiamond f g).domDomCongr (finCongr (by omega)) w =
          (nrDiamond f (g.curryLeft (w 0))).domDomCongr (finCongr (by omega))
            (Fin.tail w ∘ finCongr (Nat.succ_add n' m').symm) + ((n' : ℤ).negOnePow : ℤˣ) •
            (nrDiamond (f.curryLeft (w 0)) g).domDomCongr (finCongr heq1.symm) (Fin.tail w) := by
        have hc := congrArg (· (Fin.tail w ∘ finCongr heq1.symm)) (curryLeft_nrDiamond f g (w 0))
        simp only [curryLeft_apply_apply, add_apply, smul_apply, domDomCongr_apply] at hc ⊢
        exact (congrArg (nrDiamond f g) (by ext ⟨i, _⟩; cases i <;> rfl)).trans
          (hc.trans (by congr 1))
      rw [hlhs, ihn (g.curryLeft (w 0)), ihm (f.curryLeft (w 0)) g,
        Equiv.Perm.addShuffles_succ_succ, Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map,
        Finset.smul_sum]; congr 1
      · refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [Equiv.Perm.sign_addShuffleLeft, curryLeft_apply_apply]; congr 2; ext r
        refine Fin.cases ?_ (fun _ ↦ by simp [Fin.tail]) r
        simp only [Fin.cons_zero]; congr 1; ext i
        exact Fin.cases (by simp [Matrix.vecCons]) (fun _ ↦ by simp [Matrix.vecCons, Fin.tail]) i
      · refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [Equiv.Perm.sign_addShuffleRight, smul_smul]
        set z := g fun i : Fin (n' + 1) ↦ Fin.tail w (τ (Fin.castAdd m' i))
        set u : Fin m' → V := fun j ↦ Fin.tail w (τ (Fin.natAdd (n' + 1) j))
        have harg : (Fin.cons
            (g fun i ↦ w (Equiv.Perm.addShuffleRight τ (Fin.castAdd (m' + 1) i)))
            (fun j ↦ w (Equiv.Perm.addShuffleRight τ (Fin.natAdd (n' + 1) j)))) =
            Matrix.vecCons z (Matrix.vecCons (w 0) u) := by
          ext r; refine Fin.cases (by simp [z, Fin.tail]) (fun j ↦ ?_) r
          exact Fin.cases (by simp [Matrix.vecCons])
            (fun _ ↦ by simp [Matrix.vecCons, u, Fin.tail]) j
        have hswap := f.map_swap (Matrix.vecCons (w 0) (Matrix.vecCons z u))
          (Fin.zero_ne_one : (0 : Fin (m' + 2)) ≠ 1)
        rw [Matrix.cons_cons_comp_swap_zero_one] at hswap
        have hf : f (Matrix.vecCons z (Matrix.vecCons (w 0) u)) =
            -(f.curryLeft (w 0) (Fin.cons z u)) := by
          rw [curryLeft_apply_apply, show Fin.cons z u = Matrix.vecCons z u from rfl, hswap]
        rw [harg, hf, smul_neg, ← Units.neg_smul, negOnePow_nat_eq_neg_pow_succ, neg_mul]

/-- **Explicit `(n, m)`-shuffle formula for `nrDiamond`** on `Fin ((m + 1) + n - 1)`. -/
theorem nrDiamond_succ_apply {m n : ℕ} (f : V [⋀^Fin (m + 1)]→ₗ[R] V)
    (g : V [⋀^Fin n]→ₗ[R] V) (w : Fin ((m + 1) + n - 1) → V) :
    nrDiamond f g w = ∑ σ ∈ Equiv.Perm.addShuffles n m, Equiv.Perm.sign σ •
        f (Fin.cons (g fun i ↦ w (Fin.cast (by omega) (σ (Fin.castAdd m i))))
          (fun j ↦ w (Fin.cast (by omega) (σ (Fin.natAdd n j))))) := by
  have h := nrDiamond_domDomCongr_succ_apply f g (fun k : Fin (n + m) ↦ w (Fin.cast (by omega) k))
  simp only [domDomCongr_apply] at h; exact (congrArg (nrDiamond f g) (by ext i; simp)).trans h

@[simp, grind =] theorem nrDiamond_one_zero_apply (f : V [⋀^Fin 1]→ₗ[R] V)
    (g : V [⋀^Fin 0]→ₗ[R] V) (w : Fin 0 → V) : nrDiamond f g w = f ![g ![]] := by
  rw [Subsingleton.elim w ![]]
  simp [nrDiamond, nrDiamondStep, nrDiamondStepZero, constZeroLinear, evalOneLinear,
    evalZeroLinear]

@[simp, grind =] theorem nrDiamond_one_one_apply (f g : V [⋀^Fin 1]→ₗ[R] V) (u : V) :
    nrDiamond f g ![u] = f ![g ![u]] := by
  have hc := congrArg (· ![]) (curryLeft_nrDiamond_one_left f g u)
  simp only [curryLeft_apply_apply, domDomCongr_apply, finCongr_refl, Equiv.coe_refl,
    Function.comp_id] at hc; rwa [nrDiamond_one_zero_apply, curryLeft_apply_apply] at hc

private lemma alt_two_swap (π : V [⋀^Fin 2]→ₗ[R] V) (a b : V) : π ![a, b] = -π ![b, a] := by
  have hswap := π.map_swap ![b, a] (by decide : (0 : Fin 2) ≠ 1)
  rwa [show (![b, a] ∘ Equiv.swap (0 : Fin 2) 1) = ![a, b] by ext i; fin_cases i <;> rfl] at hswap

@[simp, grind =] theorem nrDiamond_two_zero_apply (π : V [⋀^Fin 2]→ₗ[R] V)
    (g : V [⋀^Fin 0]→ₗ[R] V) (u : V) : nrDiamond π g ![u] = π ![g ![], u] := by
  have hc := congrArg (· ![]) (curryLeft_nrDiamond_zero_right π g u)
  simp only [curryLeft_apply_apply, neg_apply] at hc
  rw [hc, nrDiamond_one_zero_apply, curryLeft_apply_apply, alt_two_swap, neg_neg]

@[simp, grind =] theorem nrDiamond_two_one_apply (π : V [⋀^Fin 2]→ₗ[R] V)
    (T : V [⋀^Fin 1]→ₗ[R] V) (u v : V) :
    nrDiamond π T ![u, v] = π ![T ![u], v] - π ![T ![v], u] := by
  have hc := congrArg (· ![v]) (curryLeft_nrDiamond π T u)
  simp only [curryLeft_apply_apply, add_apply, domDomCongr_apply, finCongr_refl, Equiv.coe_refl,
    Function.comp_id] at hc
  have h1 : (nrDiamond π (T.curryLeft u)) ![v] = π ![T ![u], v] := by
    rw [nrDiamond_two_zero_apply]; rfl
  have h2 : (((0 : ℕ) : ℤ).negOnePow • nrDiamond (π.curryLeft u) T) ![v] = -π ![T ![v], u] := by
    simp only [Nat.cast_zero, Int.negOnePow_zero, one_smul, nrDiamond_one_one_apply,
      curryLeft_apply_apply]; exact alt_two_swap π u (T ![v])
  rw [h1, h2, ← sub_eq_add_neg] at hc; exact hc

@[simp, grind =] theorem nrDiamond_one_two_apply (T : V [⋀^Fin 1]→ₗ[R] V)
    (π : V [⋀^Fin 2]→ₗ[R] V) (u v : V) : nrDiamond T π ![u, v] = T ![π ![u, v]] := by
  have hc := congrArg (· ![v]) (curryLeft_nrDiamond_one_left T π u)
  simpa only [curryLeft_apply_apply, domDomCongr_apply, finCongr_refl, Equiv.coe_refl,
    Function.comp_id, nrDiamond_one_one_apply] using hc

@[simp, grind =] theorem nrDiamond_two_two_apply (π₁ π₂ : V [⋀^Fin 2]→ₗ[R] V) (x y z : V) :
    nrDiamond π₁ π₂ ![x, y, z] =
      π₁ ![π₂ ![x, y], z] - π₁ ![π₂ ![x, z], y] + π₁ ![π₂ ![y, z], x] := by
  have hc := congrArg (· ![y, z]) (curryLeft_nrDiamond π₁ π₂ x)
  simp only [curryLeft_apply_apply, add_apply, domDomCongr_apply, finCongr_refl, Equiv.coe_refl,
    Function.comp_id, Nat.cast_one, Int.negOnePow_one, Units.neg_smul, one_smul, neg_apply] at hc
  rw [nrDiamond_two_one_apply, nrDiamond_one_two_apply] at hc
  simp only [curryLeft_apply_apply] at hc
  rw [alt_two_swap π₁ x (π₂ ![y, z]), neg_neg] at hc; exact hc

/-- **Jacobi characterization**: `nrDiamond π π = 0` iff `π` satisfies the Lie Jacobi identity. -/
@[simp, grind =] theorem nrDiamond_self_eq_zero_iff (π : V [⋀^Fin 2]→ₗ[R] V) :
    nrDiamond π π = 0 ↔
      ∀ x y z : V, π ![x, π ![y, z]] = π ![π ![x, y], z] + π ![y, π ![x, z]] := by
  constructor
  · intro h x y z; have h0 : nrDiamond π π ![x, y, z] = 0 := by rw [h, zero_apply]
    rw [nrDiamond_two_two_apply, alt_two_swap π (π ![x, z]) y, alt_two_swap π (π ![y, z]) x,
      sub_neg_eq_add, ← sub_eq_add_neg, sub_eq_zero] at h0; exact h0.symm
  · intro h; ext w; rw [show w = ![w 0, w 1, w 2] by ext i; fin_cases i <;> rfl, zero_apply,
      nrDiamond_two_two_apply, alt_two_swap π (π ![w 0, w 2]) (w 1),
      alt_two_swap π (π ![w 1, w 2]) (w 0), h (w 0) (w 1) (w 2)]; abel

end Diamond

/-! ### 3. Graded Pre-Lie Algebra, Nijenhuis–Richardson Bracket, and DG Lie Algebra -/

section GradedBracket

/-- The total Nijenhuis–Richardson cochain space `⨁ n : ℕ, (V [⋀^Fin n]→ₗ[R] V)`. -/
abbrev NRCochain (R : Type u) (V : Type v) [CommRing R] [AddCommGroup V] [Module R V] :=
  ⨁ n : ℕ, (V [⋀^Fin n]→ₗ[R] V)

/-- Internal `ℤ`-grading on `NRCochain R V` by arity `p ≥ 0` (and `⊥` for `p < 0`). -/
def nrGrading (R : Type u) (V : Type v) [CommRing R] [AddCommGroup V] [Module R V] (p : ℤ) :
    Submodule R (NRCochain R V) :=
  if p < 0 then ⊥ else LinearMap.range (DirectSum.lof R ℕ (fun n ↦ V [⋀^Fin n]→ₗ[R] V) p.toNat)

private def nrTotalDiamondLeft {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V]
    [Module R V] : ∀ m : ℕ, (V [⋀^Fin m]→ₗ[R] V) →ₗ[R] NRCochain R V →ₗ[R] NRCochain R V
  | 0 => 0
  | m + 1 => (DirectSum.toModule R ℕ ((V [⋀^Fin (m + 1)]→ₗ[R] V) →ₗ[R] NRCochain R V) fun n ↦
      (LinearMap.llcomp R (V [⋀^Fin (m + 1)]→ₗ[R] V) (V [⋀^Fin ((m + 1) + n - 1)]→ₗ[R] V)
        (NRCochain R V) (DirectSum.lof R ℕ (fun k ↦ V [⋀^Fin k]→ₗ[R] V) ((m + 1) + n - 1))).comp
        (nrDiamond (m := m + 1) (n := n)).flip).flip

/-- The total Nijenhuis–Richardson diamond product on `NRCochain R V`. -/
def nrTotalDiamond (R : Type u) (V : Type v) [CommRing R] [AddCommGroup V] [Module R V] :
    NRCochain R V →ₗ[R] NRCochain R V →ₗ[R] NRCochain R V :=
  DirectSum.toModule R ℕ (NRCochain R V →ₗ[R] NRCochain R V) nrTotalDiamondLeft

private def nrBracketLeft {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]
    (m : ℕ) : (V [⋀^Fin m]→ₗ[R] V) →ₗ[R] NRCochain R V →ₗ[R] NRCochain R V :=
  (DirectSum.toModule R ℕ ((V [⋀^Fin m]→ₗ[R] V) →ₗ[R] NRCochain R V) fun n ↦
    (((nrTotalDiamond R V).comp (DirectSum.lof R ℕ (fun k ↦ V [⋀^Fin k]→ₗ[R] V) m)).flip.comp
      (DirectSum.lof R ℕ (fun k ↦ V [⋀^Fin k]→ₗ[R] V) n)) +
    (-((((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow : ℤˣ)) •
      (((nrTotalDiamond R V).comp (DirectSum.lof R ℕ (fun k ↦ V [⋀^Fin k]→ₗ[R] V) n)).flip.comp
        (DirectSum.lof R ℕ (fun k ↦ V [⋀^Fin k]→ₗ[R] V) m)).flip).flip

/-- The **Nijenhuis–Richardson graded Lie bracket** on `NRCochain R V`. -/
def nrBracket (R : Type u) (V : Type v) [CommRing R] [AddCommGroup V] [Module R V] :
    NRCochain R V →ₗ[R] NRCochain R V →ₗ[R] NRCochain R V :=
  DirectSum.toModule R ℕ (NRCochain R V →ₗ[R] NRCochain R V) nrBracketLeft

section NRGradingAPI
variable {R : Type u} {V : Type v} [CommRing R] [AddCommGroup V] [Module R V]

private lemma map_units_smul_right {M₁ M₂ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] (L : M₁ →ₗ[R] M₂) (u : ℤˣ) (x : M₁) :
    L (u • x) = u • L x := by rcases Int.units_eq_one_or u with rfl | rfl <;> simp

theorem nrGrading_def (p : ℤ) : nrGrading R V p = if p < 0 then ⊥
    else LinearMap.range (DirectSum.lof R ℕ (fun n ↦ V [⋀^Fin n]→ₗ[R] V) p.toNat) := by rfl

@[simp, grind =] theorem nrGrading_of_neg {p : ℤ} (hp : p < 0) : nrGrading R V p = ⊥ := by
  simp [nrGrading_def, hp]

@[simp, grind =] theorem nrGrading_natCast (n : ℕ) : nrGrading R V (n : ℤ) =
    LinearMap.range (DirectSum.lof R ℕ (fun k ↦ V [⋀^Fin k]→ₗ[R] V) n) := by
  simp [nrGrading_def, Int.not_lt.mpr (Int.natCast_nonneg n)]

theorem lof_mem_nrGrading (n : ℕ) (f : V [⋀^Fin n]→ₗ[R] V) :
    DirectSum.lof R ℕ (fun k ↦ V [⋀^Fin k]→ₗ[R] V) n f ∈ nrGrading R V (n : ℤ) := by
  rw [nrGrading_natCast]; exact LinearMap.mem_range_self _ f

@[grind =] theorem mem_nrGrading_natCast_iff {n : ℕ} {x : NRCochain R V} :
    x ∈ nrGrading R V (n : ℤ) ↔
      ∃ f : V [⋀^Fin n]→ₗ[R] V, DirectSum.lof R ℕ (fun k ↦ V [⋀^Fin k]→ₗ[R] V) n f = x := by
  rw [nrGrading_natCast, LinearMap.mem_range]

private lemma nrGrading_elim₂ {p q : ℤ} {x y : NRCochain R V} (hx : x ∈ nrGrading R V p)
    (hy : y ∈ nrGrading R V q) (P : ℤ → ℤ → NRCochain R V → NRCochain R V → Prop)
    (hzL : ∀ p q y, P p q 0 y) (hzR : ∀ p q x, P p q x 0)
    (hlof : ∀ (m n : ℕ) (f : V [⋀^Fin m]→ₗ[R] V) (g : V [⋀^Fin n]→ₗ[R] V),
      P m n (DirectSum.lof R ℕ _ m f) (DirectSum.lof R ℕ _ n g)) : P p q x y := by
  by_cases hp : p < 0; · rw [nrGrading_of_neg hp] at hx; subst hx; exact hzL p q y
  by_cases hq : q < 0; · rw [nrGrading_of_neg hq] at hy; subst hy; exact hzR p q x
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hp)
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hq)
  obtain ⟨f, rfl⟩ := mem_nrGrading_natCast_iff.mp hx
  obtain ⟨g, rfl⟩ := mem_nrGrading_natCast_iff.mp hy; exact hlof m n f g

/-- Internal direct-sum decomposition of `NRCochain R V` by `nrGrading R V`. -/
noncomputable instance instDecompositionNRGrading : DirectSum.Decomposition (nrGrading R V) := by
  have hEq : nrGrading R V = fun p : ℤ ↦ ⨆ n : ℕ, ⨆ _ : (n : ℤ) = p,
      DirectSum.summand R (fun k : ℕ ↦ V [⋀^Fin k]→ₗ[R] V) n := by
    funext p; by_cases hp : p < 0
    · rw [nrGrading_of_neg hp]; symm; simp [show ∀ n : ℕ, (n : ℤ) ≠ p by intro n; omega]
    · simp only [nrGrading_def, hp, ↓reduceIte, ← DirectSum.summand_def]
      symm; refine le_antisymm (iSup_le fun n ↦ iSup_le fun hn ↦ ?_)
        (le_iSup₂_of_le p.toNat (Int.toNat_of_nonneg (not_lt.mp hp)) le_rfl)
      obtain rfl : n = p.toNat := by omega
      exact le_rfl
  rw [hEq]; exact ((DirectSum.isInternal_summand (R := R)
    (M := fun k : ℕ ↦ V [⋀^Fin k]→ₗ[R] V)).iSup_fiber Nat.cast).chooseDecomposition

theorem nrTotalDiamond_def (m n : ℕ) (f : V [⋀^Fin m]→ₗ[R] V) (g : V [⋀^Fin n]→ₗ[R] V) :
    nrTotalDiamond R V (DirectSum.lof R ℕ _ m f) (DirectSum.lof R ℕ _ n g) =
      match m with
      | 0 => 0
      | m' + 1 => DirectSum.lof R ℕ _ ((m' + 1) + n - 1) (nrDiamond f g) := by
  cases m <;> simp [nrTotalDiamond, nrTotalDiamondLeft]

@[simp, grind =] theorem nrTotalDiamond_lof_zero_left (f : V [⋀^Fin 0]→ₗ[R] V)
    (y : NRCochain R V) : nrTotalDiamond R V (DirectSum.lof R ℕ _ 0 f) y = 0 := by
  simp [nrTotalDiamond, nrTotalDiamondLeft]

@[simp, grind =] theorem nrTotalDiamond_lof_succ_left (m n : ℕ) (f : V [⋀^Fin (m + 1)]→ₗ[R] V)
    (g : V [⋀^Fin n]→ₗ[R] V) :
    nrTotalDiamond R V (DirectSum.lof R ℕ _ (m + 1) f) (DirectSum.lof R ℕ _ n g) =
      DirectSum.lof R ℕ _ ((m + 1) + n - 1) (nrDiamond f g) := by
  simp [nrTotalDiamond, nrTotalDiamondLeft]

/-- The total Nijenhuis–Richardson diamond maps degrees `(p, q)` to degree `p + q - 1`. -/
theorem nrTotalDiamond_mem_nrGrading {p q : ℤ} {x y : NRCochain R V}
    (hx : x ∈ nrGrading R V p) (hy : y ∈ nrGrading R V q) :
    nrTotalDiamond R V x y ∈ nrGrading R V (p + q - 1) := by
  refine nrGrading_elim₂ hx hy (fun p q x y ↦ nrTotalDiamond R V x y ∈ nrGrading R V (p + q - 1))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) fun m n f g ↦ ?_
  cases m with
  | zero => simp
  | succ m' =>
    rw [nrTotalDiamond_lof_succ_left,
      show ((m' + 1 : ℕ) : ℤ) + (n : ℤ) - 1 = (((m' + 1) + n - 1 : ℕ) : ℤ) by omega]
    exact lof_mem_nrGrading _ _

private def nrInterior (v : V) : NRCochain R V →ₗ[R] NRCochain R V :=
  DirectSum.toModule R ℕ (NRCochain R V) fun
    | 0 => 0
    | k + 1 => (DirectSum.lof R ℕ (fun d ↦ V [⋀^Fin d]→ₗ[R] V) k).comp (curryLeftLinearMap.flip v)

private lemma nrInterior_lof_zero (v : V) (f : V [⋀^Fin 0]→ₗ[R] V) :
    nrInterior v (DirectSum.lof R ℕ _ 0 f) = 0 := by simp [nrInterior]

private lemma nrInterior_lof_succ (v : V) (k : ℕ) (f : V [⋀^Fin (k + 1)]→ₗ[R] V) :
    nrInterior v (DirectSum.lof R ℕ _ (k + 1) f) = DirectSum.lof R ℕ _ k (f.curryLeft v) := by
  simp [nrInterior]

private lemma nrInterior_mem {p : ℤ} {x : NRCochain R V} (hx : x ∈ nrGrading R V p) (v : V) :
    nrInterior v x ∈ nrGrading R V (p - 1) := by
  by_cases hp : p < 0; · rw [nrGrading_of_neg hp] at hx; subst hx; simp
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hp)
  obtain ⟨f, rfl⟩ := mem_nrGrading_natCast_iff.mp hx
  rcases m with _ | k; · simp [nrInterior_lof_zero]
  rw [nrInterior_lof_succ, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega]
  exact lof_mem_nrGrading k (f.curryLeft v)

private lemma eq_of_nrInterior_eq {k : ℕ} {x y : NRCochain R V}
    (hx : x ∈ nrGrading R V ((k + 1 : ℕ) : ℤ)) (hy : y ∈ nrGrading R V ((k + 1 : ℕ) : ℤ))
    (h : ∀ v : V, nrInterior v x = nrInterior v y) : x = y := by
  obtain ⟨f, rfl⟩ := mem_nrGrading_natCast_iff.mp hx
  obtain ⟨g, rfl⟩ := mem_nrGrading_natCast_iff.mp hy
  refine congrArg (DirectSum.lof R ℕ _ (k + 1)) (curryLeft_injective (LinearMap.ext fun v ↦ ?_))
  have hv := h v; rw [nrInterior_lof_succ, nrInterior_lof_succ] at hv
  exact DirectSum.of_injective k hv

private lemma lof_domDomCongr {a b : ℕ} (hab : a = b) (φ : V [⋀^Fin a]→ₗ[R] V) :
    DirectSum.lof R ℕ (fun k ↦ V [⋀^Fin k]→ₗ[R] V) b (φ.domDomCongr (finCongr hab)) =
      DirectSum.lof R ℕ (fun k ↦ V [⋀^Fin k]→ₗ[R] V) a φ := by subst hab; simp

private lemma nrInterior_nrTotalDiamond {p q : ℤ} {x y : NRCochain R V}
    (hx : x ∈ nrGrading R V p) (hy : y ∈ nrGrading R V q) (v : V) :
    nrInterior v (nrTotalDiamond R V x y) = nrTotalDiamond R V x (nrInterior v y) +
      ((q - 1).negOnePow : ℤˣ) • nrTotalDiamond R V (nrInterior v x) y := by
  refine nrGrading_elim₂ hx hy (fun _ q x y ↦ nrInterior v (nrTotalDiamond R V x y) =
    nrTotalDiamond R V x (nrInterior v y) +
      ((q - 1).negOnePow : ℤˣ) • nrTotalDiamond R V (nrInterior v x) y)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) fun m n f g ↦ ?_
  rcases m with _ | _ | m''
  · simp [nrInterior_lof_zero]
  · rcases n with _ | n'
    · simp [nrInterior_lof_zero, nrInterior_lof_succ]
    · rw [nrTotalDiamond_lof_succ_left, nrInterior_lof_succ, nrInterior_lof_succ,
        nrTotalDiamond_lof_zero_left, smul_zero, add_zero, nrTotalDiamond_lof_succ_left,
        ← lof_domDomCongr (by omega : 1 + (n' + 1) - 1 = n' + 1) (nrDiamond f g),
        nrInterior_lof_succ, curryLeft_nrDiamond_one_left, lof_domDomCongr]
  · rcases n with _ | n'
    · rw [nrTotalDiamond_lof_succ_left, nrInterior_lof_zero, LinearMap.map_zero, zero_add,
        nrInterior_lof_succ, nrTotalDiamond_lof_succ_left]
      change nrInterior v (DirectSum.lof R ℕ _ (m'' + 1) (nrDiamond f g)) =
        (((0 : ℕ) : ℤ) - 1).negOnePow • DirectSum.lof R ℕ _ m'' (nrDiamond (f.curryLeft v) g)
      rw [nrInterior_lof_succ, curryLeft_nrDiamond_zero_right, map_neg]; simp
    · rw [nrTotalDiamond_lof_succ_left, nrInterior_lof_succ, nrInterior_lof_succ,
        nrTotalDiamond_lof_succ_left, nrTotalDiamond_lof_succ_left,
        show ((n' + 1 : ℕ) : ℤ) - 1 = (n' : ℤ) by omega,
        ← lof_domDomCongr (by omega : (m'' + 2) + (n' + 1) - 1 = ((m'' + 1) + n') + 1)
          (nrDiamond f g), nrInterior_lof_succ, curryLeft_nrDiamond, map_add,
        map_units_smul_right, lof_domDomCongr]; congr 2

private lemma nrAssoc_eq_zero_of_nonpos {p q r : ℤ} {x y z : NRCochain R V}
    (hx : x ∈ nrGrading R V p) (hy : y ∈ nrGrading R V q) (hz : z ∈ nrGrading R V r)
    (h : p ≤ 0 ∨ q < 0 ∨ r < 0) :
    nrTotalDiamond R V (nrTotalDiamond R V x y) z -
      nrTotalDiamond R V x (nrTotalDiamond R V y z) = 0 := by
  rcases h with hp | hq | hr
  · by_cases hneg : p < 0
    · rw [nrGrading_of_neg hneg] at hx; subst hx; simp
    · obtain rfl : p = (0 : ℕ) := by omega
      obtain ⟨f, rfl⟩ := mem_nrGrading_natCast_iff.mp hx; simp
  · rw [nrGrading_of_neg hq] at hy; subst hy; simp
  · rw [nrGrading_of_neg hr] at hz; subst hz; simp

/-- **Right pre-Lie associator identity** for `nrTotalDiamond` on `NRCochain R V`. -/
theorem nrTotalDiamond_preLie {p q r : ℤ} {x y z : NRCochain R V}
    (hx : x ∈ nrGrading R V p) (hy : y ∈ nrGrading R V q) (hz : z ∈ nrGrading R V r) :
    nrTotalDiamond R V (nrTotalDiamond R V x y) z -
      nrTotalDiamond R V x (nrTotalDiamond R V y z) =
      (((q - 1) * (r - 1)).negOnePow : ℤˣ) •
        (nrTotalDiamond R V (nrTotalDiamond R V x z) y -
          nrTotalDiamond R V x (nrTotalDiamond R V z y)) := by
  let A (a b c : NRCochain R V) : NRCochain R V :=
    nrTotalDiamond R V (nrTotalDiamond R V a b) c - nrTotalDiamond R V a (nrTotalDiamond R V b c)
  change A x y z = (((q - 1) * (r - 1)).negOnePow : ℤˣ) • A x z y
  have hmemA {a b c : NRCochain R V} {pa qb rc : ℤ} (ha : a ∈ nrGrading R V pa)
      (hb : b ∈ nrGrading R V qb) (hc : c ∈ nrGrading R V rc) :
      A a b c ∈ nrGrading R V (pa + qb + rc - 2) := by
    refine sub_mem ?_ ?_
    · convert nrTotalDiamond_mem_nrGrading (nrTotalDiamond_mem_nrGrading ha hb) hc using 2; omega
    · convert nrTotalDiamond_mem_nrGrading ha (nrTotalDiamond_mem_nrGrading hb hc) using 2; omega
  suffices ∀ (S : ℕ) (p q r : ℤ) (x y z : NRCochain R V),
      x ∈ nrGrading R V p → y ∈ nrGrading R V q → z ∈ nrGrading R V r →
      (1 ≤ p ∧ 0 ≤ q ∧ 0 ≤ r → p + q + r ≤ S) →
      A x y z = (((q - 1) * (r - 1)).negOnePow : ℤˣ) • A x z y from
    this (p + q + r).toNat p q r x y z hx hy hz (fun _ ↦ by omega)
  intro S; induction S with
  | zero =>
    intro p q r x y z hx hy hz hS
    have hnp : p ≤ 0 ∨ q < 0 ∨ r < 0 := by
      by_contra! hh; have := hS ⟨by omega, hh.2.1, hh.2.2⟩; omega
    dsimp only [A]; rw [nrAssoc_eq_zero_of_nonpos hx hy hz hnp,
      nrAssoc_eq_zero_of_nonpos hx hz hy (by tauto), smul_zero]
  | succ S ih =>
    intro p q r x y z hx hy hz hS
    by_cases hnp : p ≤ 0 ∨ q < 0 ∨ r < 0
    · dsimp only [A]; rw [nrAssoc_eq_zero_of_nonpos hx hy hz hnp,
        nrAssoc_eq_zero_of_nonpos hx hz hy (by tauto), smul_zero]
    push Not at hnp; obtain ⟨hp, hq, hr⟩ := hnp
    by_cases hsum2 : p + q + r ≤ 2
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ p)
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hq
      obtain ⟨l, rfl⟩ := Int.eq_ofNat_of_zero_le hr
      obtain ⟨f, rfl⟩ := mem_nrGrading_natCast_iff.mp hx
      obtain ⟨g, rfl⟩ := mem_nrGrading_natCast_iff.mp hy
      obtain ⟨w, rfl⟩ := mem_nrGrading_natCast_iff.mp hz
      have hcases : (m = 1 ∧ n = 0 ∧ l = 0) ∨ (m = 1 ∧ n = 0 ∧ l = 1) ∨
          (m = 1 ∧ n = 1 ∧ l = 0) ∨ (m = 2 ∧ n = 0 ∧ l = 0) := by omega
      rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · simp [A]
      · simp only [A, Nat.reduceAdd, Nat.reduceSub, Nat.cast_zero, Nat.cast_one, sub_self,
          mul_zero, Int.negOnePow_zero, one_smul, nrTotalDiamond_lof_succ_left,
          nrTotalDiamond_lof_zero_left, LinearMap.map_zero, zero_sub]
        symm; rw [sub_eq_zero]; exact congrArg (DirectSum.lof R ℕ (fun k ↦ V [⋀^Fin k]→ₗ[R] V) 0)
          (by ext v; rw [Subsingleton.elim v ![], nrDiamond_one_zero_apply,
            nrDiamond_one_one_apply, nrDiamond_one_zero_apply, nrDiamond_one_zero_apply])
      · simp only [A, Nat.reduceAdd, Nat.reduceSub, Nat.cast_zero, Nat.cast_one, sub_self,
          zero_mul, Int.negOnePow_zero, one_smul, nrTotalDiamond_lof_succ_left,
          nrTotalDiamond_lof_zero_left, LinearMap.map_zero]
        rw [sub_eq_zero]; exact congrArg (DirectSum.lof R ℕ (fun k ↦ V [⋀^Fin k]→ₗ[R] V) 0)
          (by ext v; rw [Subsingleton.elim v ![], nrDiamond_one_zero_apply,
            nrDiamond_one_one_apply, nrDiamond_one_zero_apply, nrDiamond_one_zero_apply])
      · simp only [A, Nat.reduceAdd, Nat.reduceSub, Nat.cast_zero, zero_sub, neg_mul_neg, one_mul,
          Int.negOnePow_one, Units.neg_smul, one_smul, nrTotalDiamond_lof_succ_left,
          nrTotalDiamond_lof_zero_left, LinearMap.map_zero, sub_zero]; rw [← map_neg]
        exact congrArg (DirectSum.lof R ℕ (fun k ↦ V [⋀^Fin k]→ₗ[R] V) 0) (by
          ext v; rw [Subsingleton.elim v ![], neg_apply, nrDiamond_one_zero_apply,
            nrDiamond_one_zero_apply, nrDiamond_two_zero_apply, nrDiamond_two_zero_apply,
            alt_two_swap f (g ![]) (w ![])])
    · obtain ⟨k, hk_eq⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ p + q + r - 3)
      have hdeg : p + q + r - 2 = ((k + 1 : ℕ) : ℤ) := by omega
      have hdeg' : p + r + q - 2 = ((k + 1 : ℕ) : ℤ) := by omega
      refine eq_of_nrInterior_eq (hdeg ▸ hmemA hx hy hz)
        (by rw [Units.smul_def]; exact zsmul_mem (hdeg' ▸ hmemA hx hz hy) _) fun v ↦ ?_
      have hder (b c : NRCochain R V) (qb rc : ℤ) (hb : b ∈ nrGrading R V qb)
          (hc : c ∈ nrGrading R V rc) : nrInterior v (A x b c) = A x b (nrInterior v c) +
            ((rc - 1).negOnePow : ℤˣ) • A x (nrInterior v b) c +
            (((qb - 1) + (rc - 1)).negOnePow : ℤˣ) • A (nrInterior v x) b c := by
        dsimp only [A]
        rw [map_sub, nrInterior_nrTotalDiamond (nrTotalDiamond_mem_nrGrading hx hb) hc v,
          nrInterior_nrTotalDiamond hx hb v,
          nrInterior_nrTotalDiamond hx (nrTotalDiamond_mem_nrGrading hb hc) v,
          nrInterior_nrTotalDiamond hb hc v, show qb + rc - 1 - 1 = (qb - 1) + (rc - 1) by omega]
        simp only [map_add, LinearMap.add_apply, map_units_smul_right, LinearMap.smul_apply,
          smul_add, smul_sub, smul_smul, ← Int.negOnePow_add, add_comm (rc - 1) (qb - 1)]; abel
      have hS1 := hS ⟨hp, hq, hr⟩
      rw [map_units_smul_right, hder y z q r hy hz, hder z y r q hz hy,
        ih p q (r - 1) x y (nrInterior v z) hx hy (nrInterior_mem hz v) (fun _ ↦ by omega),
        ih p (q - 1) r x (nrInterior v y) z hx (nrInterior_mem hy v) hz (fun _ ↦ by omega),
        ih (p - 1) q r (nrInterior v x) y z (nrInterior_mem hx v) hy hz (fun _ ↦ by omega)]
      simp only [smul_add, smul_smul, ← Int.negOnePow_add]
      have hs1 : ((q - 1) * (r - 1 - 1)).negOnePow = ((q - 1) * (r - 1) + (q - 1)).negOnePow :=
        (Int.negOnePow_eq_iff _ _).mpr ⟨-(q - 1), by ring⟩
      have hs2 : ((r - 1) + (q - 1 - 1) * (r - 1)).negOnePow = ((q - 1) * (r - 1)).negOnePow :=
        (Int.negOnePow_eq_iff _ _).mpr ⟨0, by ring⟩
      have hs3 : ((q - 1) + (r - 1) + (q - 1) * (r - 1)).negOnePow =
          ((q - 1) * (r - 1) + (q - 1 + (r - 1))).negOnePow :=
        (Int.negOnePow_eq_iff _ _).mpr ⟨0, by ring⟩
      rw [hs1, hs2, hs3, add_comm (r - 1) (q - 1)]; abel

theorem nrBracket_def (m n : ℕ) (f : V [⋀^Fin m]→ₗ[R] V) (g : V [⋀^Fin n]→ₗ[R] V) :
    nrBracket R V (DirectSum.lof R ℕ _ m f) (DirectSum.lof R ℕ _ n g) =
      nrTotalDiamond R V (DirectSum.lof R ℕ _ m f) (DirectSum.lof R ℕ _ n g) -
        ((((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow : ℤˣ) •
          nrTotalDiamond R V (DirectSum.lof R ℕ _ n g) (DirectSum.lof R ℕ _ m f) := by
  simp [nrBracket, nrBracketLeft, Units.neg_smul, sub_eq_add_neg]

@[simp, grind =] theorem nrBracket_lof (m n : ℕ) (f : V [⋀^Fin m]→ₗ[R] V)
    (g : V [⋀^Fin n]→ₗ[R] V) :
    nrBracket R V (DirectSum.lof R ℕ _ m f) (DirectSum.lof R ℕ _ n g) =
      nrTotalDiamond R V (DirectSum.lof R ℕ _ m f) (DirectSum.lof R ℕ _ n g) -
        ((((m : ℤ) - 1) * ((n : ℤ) - 1)).negOnePow : ℤˣ) •
          nrTotalDiamond R V (DirectSum.lof R ℕ _ n g) (DirectSum.lof R ℕ _ m f) :=
  nrBracket_def m n f g

/-- Formula for `nrBracket` on homogeneous elements in terms of `nrTotalDiamond`. -/
theorem nrBracket_of_mem {p q : ℤ} {x y : NRCochain R V}
    (hx : x ∈ nrGrading R V p) (hy : y ∈ nrGrading R V q) :
    nrBracket R V x y = nrTotalDiamond R V x y -
      (((p - 1) * (q - 1)).negOnePow : ℤˣ) • nrTotalDiamond R V y x :=
  nrGrading_elim₂ hx hy (fun p q x y ↦ nrBracket R V x y = nrTotalDiamond R V x y -
    (((p - 1) * (q - 1)).negOnePow : ℤˣ) • nrTotalDiamond R V y x)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) nrBracket_def

/-- The Nijenhuis–Richardson bracket has degree `-1` relative to `nrGrading`. -/
theorem nrBracket_mem_nrGrading {p q : ℤ} {x y : NRCochain R V}
    (hx : x ∈ nrGrading R V p) (hy : y ∈ nrGrading R V q) :
    nrBracket R V x y ∈ nrGrading R V (p + q + (-1)) := by
  rw [nrBracket_of_mem hx hy, Units.smul_def, show p + q + (-1) = p + q - 1 by omega]
  refine sub_mem (nrTotalDiamond_mem_nrGrading hx hy) (zsmul_mem ?_ _)
  simpa [add_comm q p] using nrTotalDiamond_mem_nrGrading hy hx

/-- Graded skew-symmetry of `nrBracket` for the shifted grading `nrGrading`. -/
theorem nrBracket_skew {p q : ℤ} {x y : NRCochain R V}
    (hx : x ∈ nrGrading R V p) (hy : y ∈ nrGrading R V q) :
    nrBracket R V y x = -((((p + (-1)) * (q + (-1))).negOnePow : ℤˣ) • nrBracket R V x y) := by
  rw [nrBracket_of_mem hy hx, nrBracket_of_mem hx hy, smul_sub, smul_smul,
    show (p + (-1)) * (q + (-1)) = (p - 1) * (q - 1) by ring,
    show (q - 1) * (p - 1) = (p - 1) * (q - 1) by ring, Int.units_mul_self, one_smul, neg_sub]

/-- Graded Jacobi identity for `nrBracket` on homogeneous elements. -/
theorem nrBracket_jacobi {p q r : ℤ} {x y z : NRCochain R V}
    (hx : x ∈ nrGrading R V p) (hy : y ∈ nrGrading R V q) (hz : z ∈ nrGrading R V r) :
    nrBracket R V x (nrBracket R V y z) = nrBracket R V (nrBracket R V x y) z +
      (((p + (-1)) * (q + (-1))).negOnePow : ℤˣ) • nrBracket R V y (nrBracket R V x z) := by
  rw [nrBracket_of_mem hx (nrBracket_mem_nrGrading hy hz),
    nrBracket_of_mem (nrBracket_mem_nrGrading hx hy) hz,
    nrBracket_of_mem hy (nrBracket_mem_nrGrading hx hz),
    nrBracket_of_mem hy hz, nrBracket_of_mem hx hy, nrBracket_of_mem hx hz,
    show q + r + (-1) - 1 = (q - 1) + (r - 1) by omega,
    show p + q + (-1) - 1 = (p - 1) + (q - 1) by omega,
    show p + r + (-1) - 1 = (p - 1) + (r - 1) by omega,
    show p + (-1) = p - 1 by omega, show q + (-1) = q - 1 by omega]
  simp only [map_sub, LinearMap.sub_apply, map_units_smul_right, LinearMap.smul_apply,
    smul_sub, smul_smul, ← Int.negOnePow_add]
  rw [eq_add_of_sub_eq (nrTotalDiamond_preLie hx hy hz),
    eq_add_of_sub_eq (nrTotalDiamond_preLie hy hz hx),
    eq_add_of_sub_eq (nrTotalDiamond_preLie hz hx hy)]
  set a := p - 1; set b := q - 1; set c := r - 1
  simp only [smul_add, smul_sub, smul_smul, ← Int.negOnePow_add]
  have e1 : (a * (b + c) + b * c).negOnePow = ((a + b) * c + a * b).negOnePow := by congr 1; ring
  have e2 : (a * (b + c) + c * a).negOnePow = (a * b).negOnePow :=
    (Int.negOnePow_eq_iff _ _).mpr ⟨a * c, by ring⟩
  have e3 : (a * (b + c)).negOnePow = (a * b + a * c).negOnePow := by congr 1; ring
  have e4 : (a * b + (b * (a + c) + a * c) + a * b).negOnePow =
      ((a + b) * c + a * b).negOnePow := (Int.negOnePow_eq_iff _ _).mpr ⟨a * b, by ring⟩
  have e6 : (a * b + b * (a + c)).negOnePow = (b * c).negOnePow :=
    (Int.negOnePow_eq_iff _ _).mpr ⟨a * b, by ring⟩
  have e7 : (a * b + (b * (a + c) + a * c)).negOnePow = ((a + b) * c).negOnePow :=
    (Int.negOnePow_eq_iff _ _).mpr ⟨a * b, by ring⟩
  rw [e1, e2, e3, e4, e6, e7]; abel

/-- **Nijenhuis–Richardson theorem**: `(NRCochain R V, nrGrading R V, nrBracket R V)` is a
graded Lie algebra of degree `-1` over any commutative ring `R`. -/
theorem isGradedLieAlgebra_nrBracket :
    TauCeti.IsGradedLieAlgebra (nrGrading R V) (-1) (nrBracket R V) where
  bracket_mem {_ _ _ _} hx hy := nrBracket_mem_nrGrading hx hy
  skew {_ _ _ _} hx hy := nrBracket_skew hx hy
  jacobi {_ _ _ _ _ _} hx hy hz := nrBracket_jacobi hx hy hz

@[grind =] theorem nrBracket_lof_two_self (π : V [⋀^Fin 2]→ₗ[R] V) :
    nrBracket R V (DirectSum.lof R ℕ _ 2 π) (DirectSum.lof R ℕ _ 2 π) =
      (2 : R) • DirectSum.lof R ℕ _ 3 (nrDiamond π π) := by
  rw [nrBracket_lof, nrTotalDiamond_lof_succ_left]
  simp only [Nat.cast_ofNat, show ((2 : ℤ) - 1) * ((2 : ℤ) - 1) = 1 by ring, Int.negOnePow_one,
    Units.neg_smul, one_smul, sub_neg_eq_add, ← two_nsmul]
  rw [← Nat.cast_smul_eq_nsmul R 2, Nat.cast_ofNat]

private lemma nrTotalDiamond_right_sq_zero {π : V [⋀^Fin 2]→ₗ[R] V} (hπ : nrDiamond π π = 0)
    (m : ℕ) {x : NRCochain R V} (hx : x ∈ nrGrading R V (m : ℤ)) :
    nrTotalDiamond R V (nrTotalDiamond R V x (DirectSum.lof R ℕ _ 2 π))
      (DirectSum.lof R ℕ _ 2 π) = 0 := by
  set P : NRCochain R V := DirectSum.lof R ℕ _ 2 π
  have hP : P ∈ nrGrading R V (2 : ℤ) := lof_mem_nrGrading 2 π
  have hPP : nrTotalDiamond R V P P = 0 := by simp [P, hπ]
  have hPv (v : V) : nrTotalDiamond R V P (nrInterior v P) =
      nrTotalDiamond R V (nrInterior v P) P := by
    have h0 := nrInterior_nrTotalDiamond hP hP v
    rw [hPP, (nrInterior v).map_zero, show ((2 : ℤ) - 1).negOnePow = (-1 : ℤˣ) by decide,
      Units.neg_smul, one_smul, ← sub_eq_add_neg] at h0; exact sub_eq_zero.mp h0.symm
  induction m generalizing x with
  | zero => obtain ⟨f, rfl⟩ := mem_nrGrading_natCast_iff.mp hx; simp
  | succ m ih =>
    have hmem : nrTotalDiamond R V (nrTotalDiamond R V x P) P ∈
        nrGrading R V (((m + 3 : ℕ) : ℤ)) := by
      convert nrTotalDiamond_mem_nrGrading (nrTotalDiamond_mem_nrGrading hx hP) hP using 2; omega
    refine eq_of_nrInterior_eq hmem (zero_mem _) fun v ↦ ?_
    have hIvP : nrInterior v P ∈ nrGrading R V (1 : ℤ) := by simpa using nrInterior_mem hP v
    have hIvx : nrInterior v x ∈ nrGrading R V (m : ℤ) := by
      convert nrInterior_mem hx v using 2; omega
    rw [(nrInterior v).map_zero,
      nrInterior_nrTotalDiamond (nrTotalDiamond_mem_nrGrading hx hP) hP v,
      nrInterior_nrTotalDiamond hx hP v, show ((2 : ℤ) - 1).negOnePow = (-1 : ℤˣ) by decide]
    simp only [Units.neg_smul, one_smul, map_add, map_neg, LinearMap.add_apply,
      LinearMap.neg_apply, neg_add_rev, neg_neg, ih hIvx, zero_add]
    have hpl := nrTotalDiamond_preLie hx hP hIvP
    simp only [show ((2 : ℤ) - 1) * ((1 : ℤ) - 1) = 0 by ring, Int.negOnePow_zero, one_smul,
      hPv v] at hpl
    have hEq := congrArg (· + nrTotalDiamond R V x (nrTotalDiamond R V (nrInterior v P) P)) hpl
    simp only [sub_add_cancel] at hEq; rw [hEq]; abel

/-- If `nrDiamond π π = 0`, `nrBracket R V (DirectSum.lof R ℕ _ 2 π)` squares to zero over any
commutative ring `R` (including characteristic `2`). -/
theorem nrBracket_lof_two_sq_zero {π : V [⋀^Fin 2]→ₗ[R] V} (hπ : nrDiamond π π = 0)
    (x : NRCochain R V) : nrBracket R V (DirectSum.lof R ℕ _ 2 π)
      (nrBracket R V (DirectSum.lof R ℕ _ 2 π) x) = 0 := by
  set P : NRCochain R V := DirectSum.lof R ℕ _ 2 π
  have hP : P ∈ nrGrading R V (2 : ℤ) := lof_mem_nrGrading 2 π
  have hPP : nrTotalDiamond R V P P = 0 := by simp [P, hπ]
  induction x using DirectSum.Decomposition.inductionOn (nrGrading R V) with
  | zero => simp
  | add u w hu hw => simp [map_add, hu, hw]
  | @homogeneous p x =>
    obtain ⟨x, hx⟩ := x
    by_cases hp : p < 0; · rw [nrGrading_of_neg hp] at hx; subst hx; simp
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hp)
    have hPx : nrBracket R V P x ∈ nrGrading R V (((m + 1 : ℕ) : ℤ)) := by
      convert nrBracket_mem_nrGrading hP hx using 2; omega
    have hright : nrTotalDiamond R V (nrTotalDiamond R V x P) P = 0 :=
      nrTotalDiamond_right_sq_zero hπ m hx
    rw [nrBracket_of_mem hP hPx, nrBracket_of_mem hP hx]
    simp only [show ((2 : ℤ) - 1) * ((m : ℤ) - 1) = (m : ℤ) - 1 by ring,
      show ((2 : ℤ) - 1) * (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) by push_cast; ring, map_sub,
      LinearMap.sub_apply, map_units_smul_right, LinearMap.smul_apply, hright, smul_zero,
      sub_zero]
    have hpl := nrTotalDiamond_preLie hP hP hx
    rw [hPP, (nrTotalDiamond R V).map_zero, LinearMap.zero_apply, zero_sub,
      show ((2 : ℤ) - 1) * ((m : ℤ) - 1) = (m : ℤ) - 1 by ring, smul_sub] at hpl
    have hcancel : nrTotalDiamond R V P (nrTotalDiamond R V P x) =
        (((m : ℤ) - 1).negOnePow : ℤˣ) • nrTotalDiamond R V P (nrTotalDiamond R V x P) -
          (((m : ℤ) - 1).negOnePow : ℤˣ) • nrTotalDiamond R V (nrTotalDiamond R V P x) P := by
      simpa [neg_sub] using congrArg Neg.neg hpl
    rw [hcancel, show ((m : ℤ).negOnePow : ℤˣ) = -((m : ℤ) - 1).negOnePow from
      Int.negOnePow_eq_neg_of_odd_sub ⟨0, by omega⟩, Units.neg_smul]; abel

/-- **Chevalley–Eilenberg DG Lie algebra on `NRCochain R V`** induced by `π` with
`nrDiamond π π = 0` over any commutative ring `R`. -/
theorem isDGLieAlgebra_nrBracket_of_jacobi {π : V [⋀^Fin 2]→ₗ[R] V} (hπ : nrDiamond π π = 0) :
    TauCeti.IsDGLieAlgebra (nrGrading R V) (-1) (nrBracket R V)
      (nrBracket R V (DirectSum.lof R ℕ _ 2 π)) where
  __ := isGradedLieAlgebra_nrBracket
  map_mem {_ _} hx := by convert nrBracket_mem_nrGrading (lof_mem_nrGrading 2 π) hx using 2; omega
  sq_zero := nrBracket_lof_two_sq_zero hπ
  leibniz {p x} hx y := by
    simpa [show ((2 : ℤ) + (-1)) * (p + (-1)) = p + (-1) by ring] using
      isGradedLieAlgebra_nrBracket.jacobi_of_decomposition (lof_mem_nrGrading 2 π) hx y

end NRGradingAPI

/-! ### 4. Nontrivial Positive and Negative Separation Witnesses -/

section Witnesses

/-- The matrix commutator `[A, B] = A * B - B * A` on `Matrix (Fin 2) (Fin 2) R`. -/
def matrixCommutatorAlt (R : Type u) [CommRing R] :
    Matrix (Fin 2) (Fin 2) R [⋀^Fin 2]→ₗ[R] Matrix (Fin 2) (Fin 2) R where
  toMultilinearMap := MultilinearMap.mk' (fun v ↦ v 0 * v 1 - v 1 * v 0)
    (fun v i X Y ↦ by fin_cases i <;> simp [mul_add, add_mul] <;> abel)
    (fun v i c X ↦ by fin_cases i <;> simp [smul_sub])
  map_eq_zero_of_eq' v i j hv hij := by fin_cases i <;> fin_cases j <;> simp_all

theorem matrixCommutatorAlt_def (R : Type u) [CommRing R]
    (v : Fin 2 → Matrix (Fin 2) (Fin 2) R) :
    matrixCommutatorAlt R v = v 0 * v 1 - v 1 * v 0 := by rfl

@[simp, grind =] theorem matrixCommutatorAlt_apply (R : Type u) [CommRing R]
    (A B : Matrix (Fin 2) (Fin 2) R) : matrixCommutatorAlt R ![A, B] = A * B - B * A := by rfl

@[simp] theorem nrDiamond_matrixCommutatorAlt_self (R : Type u) [CommRing R] :
    nrDiamond (matrixCommutatorAlt R) (matrixCommutatorAlt R) = 0 := by
  rw [nrDiamond_self_eq_zero_iff]
  intro X Y Z; simp only [matrixCommutatorAlt_apply, mul_sub, sub_mul, mul_assoc]; abel

/-- The `2 × 2` matrix commutator alternating map is nonzero over any nontrivial ring. -/
theorem matrixCommutatorAlt_ne_zero (R : Type u) [CommRing R] [Nontrivial R] :
    matrixCommutatorAlt R ≠ 0 := by
  intro h
  let E01 : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let E10 : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  have h0 : matrixCommutatorAlt R ![E01, E10] 0 0 = 0 := by rw [h]; rfl
  simp [E01, E10, Matrix.mul_apply] at h0

/-- The Nijenhuis–Richardson coboundary map of `matrixCommutatorAlt R` is nonzero. -/
theorem nrBracket_matrixCommutatorAlt_ne_zero (R : Type u) [CommRing R] [Nontrivial R] :
    nrBracket R (Matrix (Fin 2) (Fin 2) R)
      (DirectSum.lof R ℕ _ 2 (matrixCommutatorAlt R)) ≠ 0 := by
  intro h
  let E01 : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  let E10 : Matrix (Fin 2) (Fin 2) R := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  let c0 : Matrix (Fin 2) (Fin 2) R [⋀^Fin 0]→ₗ[R] Matrix (Fin 2) (Fin 2) R :=
    constOfIsEmpty R _ (Fin 0) E01
  have hM := congrArg (fun z : NRCochain R (Matrix (Fin 2) (Fin 2) R) ↦ (z 1) ![E10])
    (LinearMap.congr_fun h (DirectSum.lof R ℕ _ 0 c0))
  rw [LinearMap.zero_apply, nrBracket_lof, nrTotalDiamond_lof_succ_left,
    nrTotalDiamond_lof_zero_left, smul_zero, sub_zero, DirectSum.lof_eq_of, DirectSum.of_eq_same,
    DirectSum.zero_apply, zero_apply, nrDiamond_two_zero_apply, matrixCommutatorAlt_apply] at hM
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) R ↦ M 0 0) hM
  simp [c0, E01, E10, Matrix.mul_apply] at h00

/-- Skew-symmetric binary map on `Fin 3 → R` failing the Jacobi identity. -/
def nonJacobiSkewAlt (R : Type u) [CommRing R] : (Fin 3 → R) [⋀^Fin 2]→ₗ[R] (Fin 3 → R) where
  toMultilinearMap := MultilinearMap.mk'
    (fun v ↦ ![v 0 0 * v 1 1 - v 1 0 * v 0 1, v 0 1 * v 1 2 - v 1 1 * v 0 2, 0])
    (fun v i x y ↦ by fin_cases i <;> ext k <;> fin_cases k <;> simp <;> ring)
    (fun v i c x ↦ by fin_cases i <;> ext k <;> fin_cases k <;> simp <;> ring)
  map_eq_zero_of_eq' v i j hv hij := by fin_cases i <;> fin_cases j <;> simp_all

theorem nonJacobiSkewAlt_def (R : Type u) [CommRing R] (v : Fin 2 → (Fin 3 → R)) :
    nonJacobiSkewAlt R v =
      ![v 0 0 * v 1 1 - v 1 0 * v 0 1, v 0 1 * v 1 2 - v 1 1 * v 0 2, 0] := by rfl

@[simp, grind =] theorem nonJacobiSkewAlt_apply (R : Type u) [CommRing R] (u w : Fin 3 → R) :
    nonJacobiSkewAlt R ![u, w] = ![u 0 * w 1 - w 0 * u 1, u 1 * w 2 - w 1 * u 2, 0] := by rfl

/-- The self-diamond `nrDiamond (nonJacobiSkewAlt R) (nonJacobiSkewAlt R)` is nonzero. -/
theorem nrDiamond_nonJacobiSkewAlt_self_ne_zero (R : Type u) [CommRing R] [Nontrivial R] :
    nrDiamond (nonJacobiSkewAlt R) (nonJacobiSkewAlt R) ≠ 0 := by
  intro h
  have hvec : nrDiamond (nonJacobiSkewAlt R) (nonJacobiSkewAlt R)
      ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] = 0 := by rw [h]; rfl
  rw [nrDiamond_two_two_apply] at hvec; have h0 := congrFun hvec 0; simp at h0

end Witnesses
end GradedBracket
end AlternatingMap
