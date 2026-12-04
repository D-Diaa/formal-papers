module

public import PaperLib.GroupTheory.PGroup.ExtraspecialNerve.CommutingPi1

import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Commuting $2$-Torsion Fundamental Groups of $E_n^0$ and $E_n^-$

We determine the commuting $2$-torsion fundamental groups `CommutingTorsionPi1 2 G` and simplicial
fundamental groups `SSet.commutativeFundamentalGroup 2 G = π₁(N(ℤ_2, G))` for the almost
extraspecial $2$-groups `AlmostExtraspecialTwo n` ($E_n^0 = E_n^+(2) \circ \mathbb{Z}/4\mathbb{Z}$,
$n \ge 2$) and the minus-type extraspecial $2$-groups `ExtraspecialMinusTwo n` ($E_n^-$, $n \ge 3$),
together with the non-isomorphism counterexamples against `twistedDiagSubgroup` and the sharp
infiniteness theorem for `ExtraspecialMinusTwo 2` ($Q_8 \circ D_8$).

## Main declarations

* `AlmostExtraspecialTwo.diagInv`, `AlmostExtraspecialTwo.commutingTorsionPi1TwoMulEquiv`,
  `AlmostExtraspecialTwo.commutativeFundamentalGroupTwoMulEquiv`,
  `AlmostExtraspecialTwo.not_nonempty_commutingTorsionPi1Two_mulEquiv_twistedDiag`,
  `AlmostExtraspecialTwo.not_nonempty_commutingTorsionPi1Two_mulEquiv_twistedDiag_two`:
  `CommutingTorsionPi1 2 (AlmostExtraspecialTwo n) ≃* AlmostExtraspecialTwo n` for $n \ge 2$ (order
  $2^{2n+2}$), and non-isomorphism with `twistedDiagSubgroup (AlmostExtraspecialTwo n)` (order
  $2^{2n+3}$, in particular $64 \neq 128$ at $n = 2$).
* `ExtraspecialMinusTwo.mixedInv`, `ExtraspecialMinusTwo.commutingTorsionPi1TwoMulEquiv`,
  `ExtraspecialMinusTwo.commutativeFundamentalGroupTwoMulEquiv`,
  `ExtraspecialMinusTwo.not_nonempty_commutingTorsionPi1Two_mulEquiv_twistedDiag`,
  `ExtraspecialMinusTwo.infinite_commutingTorsionPi1Two_two`,
  `ExtraspecialMinusTwo.not_nonempty_commutingTorsionPi1Two_mulEquiv_twistedDiag_two`:
  `CommutingTorsionPi1 2 (ExtraspecialMinusTwo n) ≃* ExtraspecialMinusTwo n` for $n \ge 3$, plus
  infiniteness at $n = 2$.
-/

@[expose] public section

open scoped commutatorElement BigOperators Simplicial

/-! ### `AlmostExtraspecialTwo n` ($E_n^0 = E_n^+(2) \circ \mathbb{Z}/4\mathbb{Z}$, $n \ge 2$) -/

namespace AlmostExtraspecialTwo

/-- Diagonal involution `⟨Pi.single k (1, 1), 1⟩` in `AlmostExtraspecialTwo n`. -/
def diagInv {n : ℕ} (k : Fin n) : AlmostExtraspecialTwo n := ⟨Pi.single k (1, 1), 1⟩

@[simp] theorem diagInv_vec {n : ℕ} (k : Fin n) : (diagInv k).vec = Pi.single k (1, 1) := rfl
@[simp] theorem diagInv_z {n : ℕ} (k : Fin n) : (diagInv k).z = 1 := rfl

theorem diagInv_sq {n : ℕ} (k : Fin n) : (diagInv k) ^ 2 = 1 := by
  rw [sq_eq]; refine AlmostExtraspecialTwo.ext rfl ?_
  simp only [diagInv_z, diagInv_vec, symplecticCocycle_single_self, mul_one,
    zmodTwoToFour_one, one_z]
  decide

/-- For all $n \ge 2$, `CommutingTorsionPi1 2 (AlmostExtraspecialTwo n) ≃* AlmostExtraspecialTwo n`
via `CommutingTorsionPi1.toGroup` (order $2^{2n+2}$). -/
noncomputable def commutingTorsionPi1TwoMulEquiv {n : ℕ} (hn : 2 ≤ n) :
    CommutingTorsionPi1 2 (AlmostExtraspecialTwo n) ≃* AlmostExtraspecialTwo n := by
  let emb := ofExtraspecialPlus n
  let ι := CommutingTorsionPi1.map (d := 2) emb
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  let Z := ι (CommutingTorsionPi1.of (ExtraspecialPlus.centralGen 2 n)
    (ExtraspecialPlus.centralGen_sq_two n))
  let X : Fin n → CommutingTorsionPi1 2 (AlmostExtraspecialTwo n) :=
    fun i ↦ ι (CommutingTorsionPi1.of (ExtraspecialPlus.xGen 2 i) (ExtraspecialPlus.xGen_sq_two i))
  let Y : Fin n → CommutingTorsionPi1 2 (AlmostExtraspecialTwo n) :=
    fun i ↦ ι (CommutingTorsionPi1.of (ExtraspecialPlus.yGen 2 i) (ExtraspecialPlus.yGen_sq_two i))
  let Ginv : Fin n → CommutingTorsionPi1 2 (AlmostExtraspecialTwo n) :=
    fun k ↦ CommutingTorsionPi1.of (diagInv k) (diagInv_sq k)
  let I₀ := Ginv i₀ * (X i₀ * Y i₀)⁻¹
  have hZ2 : Z ^ 2 = 1 := by
    dsimp [Z]; rw [← map_pow, CommutingTorsionPi1.of_pow_eq_one, map_one]
  have hX2 : ∀ i, X i ^ 2 = 1 := fun i ↦ by
    dsimp [X]; rw [← map_pow, CommutingTorsionPi1.of_pow_eq_one, map_one]
  have hY2 : ∀ i, Y i ^ 2 = 1 := fun i ↦ by
    dsimp [Y]; rw [← map_pow, CommutingTorsionPi1.of_pow_eq_one, map_one]
  have hG2 : ∀ k, Ginv k ^ 2 = 1 := fun k ↦ CommutingTorsionPi1.of_pow_eq_one _ _
  have hzc_plus : ∀ g : ExtraspecialPlus 2 n, Commute (ExtraspecialPlus.centralGen 2 n) g :=
    fun g ↦ (Subgroup.mem_center_iff.mp ExtraspecialPlus.centralGen_mem_center g).symm
  have hZX : ∀ i, Commute Z (X i) := fun i ↦
    (CommutingTorsionPi1.commute_of _ _ (hzc_plus _)).map ι
  have hZY : ∀ i, Commute Z (Y i) := fun i ↦
    (CommutingTorsionPi1.commute_of _ _ (hzc_plus _)).map ι
  have hXX : ∀ i j, Commute (X i) (X j) := fun i j ↦
    (CommutingTorsionPi1.commute_of _ _ (ExtraspecialPlus.commute_xGen_xGen i j)).map ι
  have hYY : ∀ i j, Commute (Y i) (Y j) := fun i j ↦
    (CommutingTorsionPi1.commute_of _ _ (ExtraspecialPlus.commute_yGen_yGen i j)).map ι
  have hXY_ne : ∀ {i j}, i ≠ j → Commute (X i) (Y j) := fun hij ↦
    (CommutingTorsionPi1.commute_of _ _ (ExtraspecialPlus.commute_xGen_yGen_of_ne hij)).map ι
  have hcomm_XY_eq : ∀ i, ⁅X i, Y i⁆ = Z := fun i ↦ by
    obtain ⟨j, hji⟩ : ∃ j : Fin n, j ≠ i :=
      if hi : i.1 = 0 then
        ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
      else ⟨⟨0, by omega⟩, fun h ↦ hi (congrArg Fin.val h).symm⟩
    dsimp [X, Y, Z]; rw [← map_commutatorElement]
    exact congrArg ι (ExtraspecialPlus.mermin_peres_plus_two hji (ExtraspecialPlus.xGen_sq_two j)
      (ExtraspecialPlus.yGen_sq_two j) (ExtraspecialPlus.xGen_sq_two i)
      (ExtraspecialPlus.yGen_sq_two i) (ExtraspecialPlus.centralGen_sq_two n))
  have hXY_sq : ∀ i, (X i * Y i) ^ 2 = Z := fun i ↦ by
    have hsw : Y i * X i = Z * (X i * Y i) := by
      have h := mul_pow_swap_of_commute (x := X i) (y := Y i)
        (by rw [hcomm_XY_eq i]; exact hZX i) 1
      have hZinv : Z⁻¹ = Z := inv_eq_of_mul_eq_one_right (by rwa [← sq])
      simpa [hcomm_XY_eq i, hZinv] using h
    calc (X i * Y i) ^ 2 = X i * (Y i * X i) * Y i := by rw [sq]; group
      _ = Z * (X i ^ 2 * Y i ^ 2) := by
          rw [hsw, ← mul_assoc (X i) Z, (hZX i).symm.eq, sq (X i), sq (Y i)]; group
      _ = Z := by rw [hX2 i, hY2 i, mul_one, mul_one]
  have hXY_inv : ∀ i, (X i * Y i)⁻¹ = Z * (X i * Y i) := fun i ↦
    inv_eq_of_mul_eq_one_right <| by
      calc (X i * Y i) * (Z * (X i * Y i)) = Z * (X i * Y i) ^ 2 := by
            rw [← mul_assoc, ((hZX i).mul_right (hZY i)).symm.eq, sq]; group
        _ = 1 := by rw [hXY_sq i, ← sq, hZ2]
  have hG_prod : ∀ {i j : Fin n}, i ≠ j →
      Ginv i * Ginv j = Z * (X i * Y i) * (X j * Y j) := fun {i j} hij ↦ by
    have hdisj : ∀ k, (diagInv i).vec k = 0 ∨ (diagInv j).vec k = 0 := fun k ↦ by
      by_cases hki : k = i
      · subst hki; exact Or.inr (Pi.single_eq_of_ne (M := fun _ ↦ ZMod 2 × ZMod 2) hij _)
      · exact Or.inl (Pi.single_eq_of_ne (M := fun _ ↦ ZMod 2 × ZMod 2) hki _)
    have hcG : Commute (diagInv i) (diagInv j) :=
      (commute_iff _ _).mpr (stdSympBilin_disjoint_support hdisj)
    let u₁ := ExtraspecialPlus.xGen 2 i * ExtraspecialPlus.xGen 2 j
    let u₂ := ExtraspecialPlus.yGen 2 i * ExtraspecialPlus.yGen 2 j
    have hu₁_sq : u₁ ^ 2 = 1 := ((ExtraspecialPlus.commute_xGen_xGen i j).mul_pow 2).trans
      (by rw [ExtraspecialPlus.xGen_sq_two, ExtraspecialPlus.xGen_sq_two, one_mul])
    have hu₂_sq : u₂ ^ 2 = 1 := ((ExtraspecialPlus.commute_yGen_yGen i j).mul_pow 2).trans
      (by rw [ExtraspecialPlus.yGen_sq_two, ExtraspecialPlus.yGen_sq_two, one_mul])
    have hcu : Commute u₁ u₂ := by
      rw [ExtraspecialPlus.commute_iff, stdSympBilin_def]
      simp only [u₁, u₂, ExtraspecialPlus.mul_vec, ExtraspecialPlus.xGen_vec,
        ExtraspecialPlus.yGen_vec, symplecticCocycle_add_left, symplecticCocycle_add_right,
        symplecticCocycle_single_ne hij, symplecticCocycle_single_ne hij.symm,
        symplecticCocycle_single_self]; decide
    have hu12_sq : (u₁ * u₂) ^ 2 = 1 :=
      (hcu.mul_pow 2).trans (by rw [hu₁_sq, hu₂_sq, one_mul])
    have hemb_eq : diagInv i * diagInv j =
        emb (ExtraspecialPlus.centralGen 2 n * (u₁ * u₂)) := by
      refine AlmostExtraspecialTwo.ext (funext fun k ↦ ?_) ?_
      · simp only [mul_vec, diagInv_vec, emb, ofExtraspecialPlus_apply, u₁, u₂,
          ExtraspecialPlus.mul_vec, ExtraspecialPlus.centralGen_vec, ExtraspecialPlus.xGen_vec,
          ExtraspecialPlus.yGen_vec, Pi.add_apply, zero_add]
        by_cases hki : k = i
        · subst hki
          simp only [Pi.single_eq_same, Pi.single_eq_of_ne (M := fun _ ↦ ZMod 2 × ZMod 2) hij]
          decide
        · by_cases hkj : k = j
          · subst hkj
            simp only [Pi.single_eq_same, Pi.single_eq_of_ne (M := fun _ ↦ ZMod 2 × ZMod 2) hki]
            decide
          · simp [Pi.single_eq_of_ne (M := fun _ ↦ ZMod 2 × ZMod 2) hki,
              Pi.single_eq_of_ne (M := fun _ ↦ ZMod 2 × ZMod 2) hkj]
      · simp only [mul_z, diagInv_z, diagInv_vec, zmodTwoToFour_zero, add_zero, emb,
          ofExtraspecialPlus_apply, u₁, u₂, ExtraspecialPlus.mul_z, ExtraspecialPlus.mul_vec,
          ExtraspecialPlus.centralGen_z, ExtraspecialPlus.centralGen_vec, ExtraspecialPlus.xGen_z,
          ExtraspecialPlus.yGen_z, ExtraspecialPlus.xGen_vec, ExtraspecialPlus.yGen_vec,
          symplecticCocycle_zero_left, symplecticCocycle_add_left, symplecticCocycle_add_right,
          symplecticCocycle_single_ne hij, symplecticCocycle_single_ne hij.symm,
          symplecticCocycle_single_self]; decide
    have hmap_rhs : ι (CommutingTorsionPi1.of (ExtraspecialPlus.centralGen 2 n * (u₁ * u₂))
        (((hzc_plus _).mul_pow 2).trans
          (by rw [ExtraspecialPlus.centralGen_sq_two, hu12_sq, one_mul]))) =
        Z * (X i * X j) * (Y i * Y j) := by
      rw [← CommutingTorsionPi1.of_mul_of_commute (ExtraspecialPlus.centralGen_sq_two n)
          hu12_sq (hzc_plus _),
        ← CommutingTorsionPi1.of_mul_of_commute hu₁_sq hu₂_sq hcu,
        ← CommutingTorsionPi1.of_mul_of_commute (ExtraspecialPlus.xGen_sq_two i)
          (ExtraspecialPlus.xGen_sq_two j) (ExtraspecialPlus.commute_xGen_xGen i j),
        ← CommutingTorsionPi1.of_mul_of_commute (ExtraspecialPlus.yGen_sq_two i)
          (ExtraspecialPlus.yGen_sq_two j) (ExtraspecialPlus.commute_yGen_yGen i j)]
      simp only [map_mul, Z, X, Y, mul_assoc]
    have hlhs : Ginv i * Ginv j = Z * (X i * X j) * (Y i * Y j) := by
      dsimp [Ginv]; rw [CommutingTorsionPi1.of_mul_of_commute _ _ hcG, ← hmap_rhs,
        CommutingTorsionPi1.map_of]; congr 1
    rw [hlhs, show Z * (X i * X j) * (Y i * Y j) = Z * X i * (X j * Y i) * Y j by group,
      (hXY_ne hij.symm).eq]; group
  have hG_eq : ∀ k : Fin n, Ginv k = I₀ * (X k * Y k) := fun k ↦ by
    by_cases hk : k = i₀
    · subst hk; dsimp [I₀]; group
    · have hp := hG_prod (Ne.symm hk)
      have hGk : Ginv k = Ginv i₀ * (Z * (X i₀ * Y i₀) * (X k * Y k)) := by
        calc Ginv k = Ginv i₀ ^ 2 * Ginv k := by rw [hG2 i₀, one_mul]
          _ = Ginv i₀ * (Ginv i₀ * Ginv k) := by rw [sq, mul_assoc]
          _ = _ := by rw [hp]
      rw [hGk]; dsimp [I₀]; rw [hXY_inv i₀]; group
  have hI₀_eq_i₁ : I₀ = Ginv i₁ * (X i₁ * Y i₁)⁻¹ := by rw [hG_eq i₁]; group
  have hG_comm_X : ∀ {k j : Fin n}, k ≠ j → Commute (Ginv k) (X j) := fun {k j} hkj ↦ by
    have hc : Commute (diagInv k) (emb (ExtraspecialPlus.xGen 2 j)) := by
      rw [commute_iff, stdSympBilin_def]
      simp [diagInv_vec, emb, ExtraspecialPlus.xGen_vec, symplecticCocycle_single_ne hkj,
        symplecticCocycle_single_ne hkj.symm]
    dsimp [Ginv, X, ι]; rw [CommutingTorsionPi1.map_of]
    exact CommutingTorsionPi1.commute_of _ _ hc
  have hG_comm_Y : ∀ {k j : Fin n}, k ≠ j → Commute (Ginv k) (Y j) := fun {k j} hkj ↦ by
    have hc : Commute (diagInv k) (emb (ExtraspecialPlus.yGen 2 j)) := by
      rw [commute_iff, stdSympBilin_def]
      simp [diagInv_vec, emb, ExtraspecialPlus.yGen_vec, symplecticCocycle_single_ne hkj,
        symplecticCocycle_single_ne hkj.symm]
    dsimp [Ginv, Y, ι]; rw [CommutingTorsionPi1.map_of]
    exact CommutingTorsionPi1.commute_of _ _ hc
  have hI₀X : ∀ j, Commute I₀ (X j) := fun j ↦ by
    by_cases hj : j = i₀
    · rw [hj, hI₀_eq_i₁]
      exact (hG_comm_X hi₀₁.symm).mul_left ((hXX i₁ i₀).mul_left (hXY_ne hi₀₁).symm).inv_left
    · exact (hG_comm_X (Ne.symm hj)).mul_left ((hXX i₀ j).mul_left (hXY_ne hj).symm).inv_left
  have hI₀Y : ∀ j, Commute I₀ (Y j) := fun j ↦ by
    by_cases hj : j = i₀
    · rw [hj, hI₀_eq_i₁]
      exact (hG_comm_Y hi₀₁.symm).mul_left ((hXY_ne hi₀₁.symm).mul_left (hYY i₁ i₀)).inv_left
    · exact (hG_comm_Y (Ne.symm hj)).mul_left ((hXY_ne (Ne.symm hj)).mul_left (hYY i₀ j)).inv_left
  have hI₀_sq : I₀ ^ 2 = Z := by
    have hcI : Commute I₀ (X i₀ * Y i₀) := (hI₀X i₀).mul_right (hI₀Y i₀)
    have h1 : 1 = I₀ ^ 2 * Z := by
      calc (1 : CommutingTorsionPi1 2 (AlmostExtraspecialTwo n)) = Ginv i₀ ^ 2 := (hG2 i₀).symm
        _ = (I₀ * (X i₀ * Y i₀)) ^ 2 := by rw [← hG_eq i₀]
        _ = I₀ ^ 2 * Z := by rw [hcI.mul_pow 2, hXY_sq i₀]
    calc I₀ ^ 2 = (I₀ ^ 2 * Z) * Z := by rw [mul_assoc, ← sq Z, hZ2, mul_one]
      _ = Z := by rw [← h1, one_mul]
  have hI₀4 : I₀ ^ 4 = 1 := by rw [show 4 = 2 * 2 from rfl, pow_mul, hI₀_sq, hZ2]
  have hgen_mem : ∀ (g : AlmostExtraspecialTwo n) (hg : g ^ 2 = 1),
      CommutingTorsionPi1.of g hg ∈ Subgroup.closure ({I₀, 1} ∪ Set.range X ∪ Set.range Y) := by
    let H := Subgroup.closure ({I₀, (1 : CommutingTorsionPi1 2 (AlmostExtraspecialTwo n))} ∪
      Set.range X ∪ Set.range Y)
    have hI₀_H : I₀ ∈ H := Subgroup.subset_closure (Or.inl (Or.inl (Set.mem_insert _ _)))
    have hX_H : ∀ i, X i ∈ H := fun i ↦ Subgroup.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))
    have hY_H : ∀ i, Y i ∈ H := fun i ↦ Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)
    have hZ_H : Z ∈ H := hI₀_sq ▸ pow_mem hI₀_H 2
    have hι_H : ∀ x : CommutingTorsionPi1 2 (ExtraspecialPlus 2 n), ι x ∈ H := by
      intro x
      have htop := CommutingTorsionPi1.eq_top_of_forall_of_mem
        (ExtraspecialPlus.of_mem_planeClosure_two (n := n))
      have hx_mem : x ∈ Subgroup.closure (({(CommutingTorsionPi1.of
          (ExtraspecialPlus.centralGen 2 n) (ExtraspecialPlus.centralGen_sq_two n)), 1} :
            Set (CommutingTorsionPi1 2 (ExtraspecialPlus 2 n))) ∪
          Set.range (fun i ↦ CommutingTorsionPi1.of (ExtraspecialPlus.xGen 2 i)
            (ExtraspecialPlus.xGen_sq_two i)) ∪
          Set.range (fun i ↦ CommutingTorsionPi1.of (ExtraspecialPlus.yGen 2 i)
            (ExtraspecialPlus.yGen_sq_two i))) := htop ▸ Subgroup.mem_top x
      refine ((Subgroup.closure_le (H.comap ι)).mpr ?_) hx_mem
      rintro y ((hyZ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · rcases Set.mem_insert_iff.mp hyZ with rfl | hy1
        · exact hZ_H
        · rw [Set.mem_singleton_iff.mp hy1]; exact one_mem _
      · exact hX_H i
      · exact hY_H i
    have hcoc0 : ∀ (w : AlmostExtraspecialTwo n) (hw : w ^ 2 = 1),
        symplecticCocycle 2 n w.vec w.vec = 0 → CommutingTorsionPi1.of w hw ∈ H :=
      fun w hw h0 ↦ by
        have h2z : 2 * w.z = 0 := by
          have hz := congrArg AlmostExtraspecialTwo.z hw
          simpa [sq_eq, h0] using hz
        have hwz : ∃ c : ZMod 2, w.z = zmodTwoToFour c := by
          have : ∀ a : ZMod 4, 2 * a = 0 → a = 0 ∨ a = 2 := by decide
          rcases this w.z h2z with h | h <;> [exact ⟨0, h⟩; exact ⟨1, h⟩]
        obtain ⟨c, hc⟩ := hwz
        let w₀ : ExtraspecialPlus 2 n := ⟨w.vec, c⟩
        have hw₀_sq : w₀ ^ 2 = 1 := by
          rw [ExtraspecialPlus.sq_eq_two]; exact ExtraspecialPlus.ext rfl h0
        have hemb_w : emb w₀ = w := AlmostExtraspecialTwo.ext rfl hc.symm
        convert hι_H (CommutingTorsionPi1.of w₀ hw₀_sq) using 1
        dsimp [ι]; rw [CommutingTorsionPi1.map_of]; congr 1; exact hemb_w.symm
    intro g hg
    rcases zmod_two_eq_zero_or_one (symplecticCocycle 2 n g.vec g.vec) with h0 | h1
    · exact hcoc0 g hg h0
    · have hex : ∃ k : Fin n, g.vec k = (1, 1) := by
        by_contra hall; push Not at hall
        have hsum : symplecticCocycle 2 n g.vec g.vec = 0 := by
          rw [symplecticCocycle_def, Finset.sum_eq_zero]; intro k _
          rcases zmod_two_eq_zero_or_one (g.vec k).1 with a | a <;>
            rcases zmod_two_eq_zero_or_one (g.vec k).2 with b | b
          · simp [a]
          · simp [a]
          · simp [b]
          · exact absurd (Prod.ext a b) (hall k)
        exact absurd (hsum ▸ h1) (by decide)
      obtain ⟨k, hk11⟩ := hex
      have hc_dg : Commute (diagInv k) g := by
        rw [commute_iff, stdSympBilin_apply, Finset.sum_eq_zero]; intro j _
        by_cases hjk : j = k
        · subst hjk; simp [diagInv_vec, hk11]
        · simp [diagInv_vec, Pi.single_eq_of_ne (M := fun _ ↦ ZMod 2 × ZMod 2) hjk]
      let g' := diagInv k * g
      have hg'_sq : g' ^ 2 = 1 :=
        (hc_dg.mul_pow 2).trans (by rw [diagInv_sq, hg, one_mul])
      have hg'_coc0 : symplecticCocycle 2 n g'.vec g'.vec = 0 := by
        have h2z : 2 * g.z + 2 = 0 := by
          have hz := congrArg AlmostExtraspecialTwo.z hg
          simpa [sq_eq, h1] using hz
        have hz' := congrArg AlmostExtraspecialTwo.z hg'_sq
        simp only [sq_eq, one_z] at hz'
        have hcalc : 2 * g'.z = 0 := by
          simp only [g', mul_z, diagInv_z]
          calc 2 * (1 + g.z + zmodTwoToFour (symplecticCocycle 2 n (diagInv k).vec g.vec))
              = (2 * g.z + 2) +
                  2 * zmodTwoToFour (symplecticCocycle 2 n (diagInv k).vec g.vec) := by ring
            _ = 0 := by rw [h2z, two_mul_zmodTwoToFour, add_zero]
        rw [hcalc, zero_add] at hz'
        exact zmodTwoToFour_injective (hz'.trans zmodTwoToFour_zero.symm)
      have hG_H : Ginv k ∈ H := by rw [hG_eq k]; exact mul_mem hI₀_H (mul_mem (hX_H k) (hY_H k))
      have hof_eq : CommutingTorsionPi1.of g hg = Ginv k * CommutingTorsionPi1.of g' hg'_sq := by
        dsimp [Ginv]; rw [CommutingTorsionPi1.of_mul_of_commute (diagInv_sq k) hg'_sq
          (by dsimp [g']; exact (Commute.refl _).mul_right hc_dg)]
        congr 1; dsimp [g']; rw [← mul_assoc, ← sq, diagInv_sq, one_mul]
      rw [hof_eq]; exact mul_mem hG_H (hcoc0 g' hg'_sq hg'_coc0)
  have hcomm_XY : ∀ i, ∃ a₁ a₂ : ℕ, ⁅X i, Y i⁆⁻¹ = I₀ ^ a₁ * (1 : _) ^ a₂ := fun i ↦ by
    refine ⟨2, 0, ?_⟩; rw [hcomm_XY_eq i, hI₀_sq, pow_zero, mul_one]
    exact inv_eq_of_mul_eq_one_right (by rwa [← sq])
  have hnf := surjective_normalFormEval (m₁ := 4) (m₂ := 1) (p := 2) (n := n)
    (by decide) (by decide) (by decide) I₀ 1 X Y hI₀4 (one_pow 1) (Commute.one_right I₀)
    hI₀X hI₀Y (fun _ ↦ Commute.one_left _) (fun _ ↦ Commute.one_left _)
    (fun {i j} _ ↦ hXX i j) (fun {i j} _ ↦ hYY i j) (fun {i j} hij ↦ hXY_ne hij)
    (fun i ↦ ⟨0, 0, by simp [hX2 i]⟩) (fun i ↦ ⟨0, 0, by simp [hY2 i]⟩) hcomm_XY
    (CommutingTorsionPi1.eq_top_of_forall_of_mem hgen_mem)
  have hsurj : Function.Surjective (CommutingTorsionPi1.toGroup 2 (AlmostExtraspecialTwo n)) := by
    intro g
    let φ := CommutingTorsionPi1.toGroup 2 (AlmostExtraspecialTwo n)
    obtain ⟨xv, hxv⟩ := exists_planeGen_vec_two φ AlmostExtraspecialTwo.vec rfl
      (fun _ _ ↦ rfl) X Y
      (fun k ↦ by simp [φ, X, ι, emb]) (fun k ↦ by simp [φ, Y, ι, emb]) g.vec
    have hφI₀ : φ I₀ = ⟨0, 3⟩ := by
      dsimp [φ, I₀, Ginv, X, Y, ι, emb]
      rw [map_mul, map_inv, map_mul]
      simp only [CommutingTorsionPi1.map_of, CommutingTorsionPi1.toGroup_of,
        ofExtraspecialPlus_xGen, ofExtraspecialPlus_yGen]
      refine AlmostExtraspecialTwo.ext (funext fun k ↦ ?_) ?_
      · simp only [mul_vec, inv_vec, diagInv_vec, xGen_vec, yGen_vec, Pi.add_apply, Pi.zero_apply]
        by_cases hk : k = i₀
        · subst hk; simp only [Pi.single_eq_same]; decide
        · simp [Pi.single_eq_of_ne (M := fun _ ↦ ZMod 2 × ZMod 2) hk]
      · simp only [mul_z, inv_z, inv_vec, mul_vec, diagInv_z, diagInv_vec, xGen_z, yGen_z,
          xGen_vec, yGen_vec, symplecticCocycle_add_left, symplecticCocycle_add_right,
          symplecticCocycle_single_self]; decide
    let d := (3 : ZMod 4) * (g.z - (φ xv).z)
    refine ⟨I₀ ^ d.val * xv, ?_⟩
    have hpow : ∀ m : ℕ, φ (I₀ ^ m) = ⟨0, (m : ZMod 4) * 3⟩ := fun m ↦ by
      induction m with
      | zero => rw [pow_zero, map_one]; exact AlmostExtraspecialTwo.ext rfl (by simp)
      | succ m ih =>
        rw [pow_succ, map_mul, ih, hφI₀]; refine AlmostExtraspecialTwo.ext (by simp) ?_
        simp only [mul_z, symplecticCocycle_zero_left, zmodTwoToFour_zero, add_zero,
          Nat.cast_add, Nat.cast_one]; ring
    rw [map_mul, hpow]
    refine AlmostExtraspecialTwo.ext (by simp only [mul_vec, zero_add]; exact hxv) ?_
    simp only [mul_z, symplecticCocycle_zero_left, zmodTwoToFour_zero, add_zero, d,
      ZMod.natCast_zmod_val]
    calc 3 * (g.z - (φ xv).z) * 3 + (φ xv).z
        = (3 * 3 : ZMod 4) * (g.z - (φ xv).z) + (φ xv).z := by ring
      _ = g.z := by rw [show (3 * 3 : ZMod 4) = 1 by decide]; ring
  have hcard : 4 * 1 * 2 ^ (2 * n) ≤ Fintype.card (AlmostExtraspecialTwo n) := by
    have hc := natCard_eq (n := n)
    rw [Nat.card_eq_fintype_card] at hc
    rw [hc, show 2 ^ (2 * n + 2) = 4 * 1 * 2 ^ (2 * n) by ring]
  exact mulEquivOfSurjectiveAndNormalForm _ hsurj _ hnf hcard

/-- Simplicial bridge for `AlmostExtraspecialTwo n` ($n \ge 2$). -/
noncomputable def commutativeFundamentalGroupTwoMulEquiv {n : ℕ} (hn : 2 ≤ n) :
    SSet.commutativeFundamentalGroup 2 (AlmostExtraspecialTwo n) ≃* AlmostExtraspecialTwo n :=
  (CommutingTorsionPi1.mulEquivCommutativeFundamentalGroup 2 _).symm.trans
    (commutingTorsionPi1TwoMulEquiv hn)

/-- For all $n \ge 2$, `CommutingTorsionPi1 2 (AlmostExtraspecialTwo n)` is NOT isomorphic to
`twistedDiagSubgroup (AlmostExtraspecialTwo n)` ($2^{2n+2} \neq 2^{2n+3}$). -/
theorem not_nonempty_commutingTorsionPi1Two_mulEquiv_twistedDiag {n : ℕ} (hn : 2 ≤ n) :
    ¬ Nonempty (CommutingTorsionPi1 2 (AlmostExtraspecialTwo n) ≃*
      twistedDiagSubgroup (AlmostExtraspecialTwo n)) := by
  rintro ⟨e⟩
  have h1 : Nat.card (AlmostExtraspecialTwo n) =
      Nat.card (twistedDiagSubgroup (AlmostExtraspecialTwo n)) :=
    Nat.card_congr ((commutingTorsionPi1TwoMulEquiv hn).symm.trans e).toEquiv
  rw [natCard_eq, natCard_twistedDiagSubgroup_almostExtraspecialTwo (by omega)] at h1
  have hpos : 0 < 2 ^ (2 * n + 2) := Nat.pos_of_ne_zero (by positivity)
  have h2 : 2 ^ (2 * n + 3) = 2 * 2 ^ (2 * n + 2) := by ring
  omega

/-- Explicit $n = 2$ non-isomorphism (`64 ≠ 128`):
`CommutingTorsionPi1 2 (AlmostExtraspecialTwo 2)` is NOT isomorphic to
`twistedDiagSubgroup (AlmostExtraspecialTwo 2)`. -/
theorem not_nonempty_commutingTorsionPi1Two_mulEquiv_twistedDiag_two :
    ¬ Nonempty (CommutingTorsionPi1 2 (AlmostExtraspecialTwo 2) ≃*
      twistedDiagSubgroup (AlmostExtraspecialTwo 2)) :=
  not_nonempty_commutingTorsionPi1Two_mulEquiv_twistedDiag (by decide)

end AlmostExtraspecialTwo

/-! ### `ExtraspecialMinusTwo n` ($n \ge 3$ isomorphism and $n = 2$ infiniteness) -/

namespace ExtraspecialMinusTwo

/-- Mixed involution `⟨Fin.cons u (Pi.single k (1, 1)), 0⟩` in `ExtraspecialMinusTwo (m + 1)`. -/
def mixedInv {m : ℕ} (u : ZMod 2 × ZMod 2) (k : Fin m) : ExtraspecialMinusTwo (m + 1) :=
  ⟨Fin.cons u (Pi.single k (1, 1)), 0⟩

@[simp] theorem mixedInv_vec {m : ℕ} (u : ZMod 2 × ZMod 2) (k : Fin m) :
    (mixedInv u k).vec = Fin.cons u (Pi.single k (1, 1)) := rfl
@[simp] theorem mixedInv_z {m : ℕ} (u : ZMod 2 × ZMod 2) (k : Fin m) : (mixedInv u k).z = 0 := rfl

theorem mixedInv_sq {m : ℕ} {u : ZMod 2 × ZMod 2} (hu : u ≠ 0) (k : Fin m) :
    (mixedInv u k) ^ 2 = 1 := by
  rw [sq_eq]; refine ExtraspecialMinusTwo.ext rfl ?_
  have h0 : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 := rfl
  simp only [mixedInv_vec, minusTwoCocycle_def, Nat.succ_pos m, ↓reduceDIte, h0, Fin.cons_zero,
    symplecticCocycle_def, Fin.sum_univ_succ, Fin.cons_succ, one_z]
  rw [show (∑ x : Fin m, (Pi.single (M := fun _ ↦ ZMod 2 × ZMod 2) k (1, 1) x).1 *
      (Pi.single (M := fun _ ↦ ZMod 2 × ZMod 2) k (1, 1) x).2) = 1 by
    rw [← symplecticCocycle_def, symplecticCocycle_single_self]; rfl]
  rcases zmod_two_eq_zero_or_one u.1 with a | a <;>
    rcases zmod_two_eq_zero_or_one u.2 with b | b
  · exact absurd (Prod.ext a b) hu
  · simp only [a, b]; decide
  · simp only [a, b]; decide
  · simp only [a, b]; decide

/-- For all $n \ge 3$, `CommutingTorsionPi1 2 (ExtraspecialMinusTwo n) ≃* ExtraspecialMinusTwo n`
via `CommutingTorsionPi1.toGroup`. -/
noncomputable def commutingTorsionPi1TwoMulEquiv {n : ℕ} (hn : 3 ≤ n) :
    CommutingTorsionPi1 2 (ExtraspecialMinusTwo n) ≃* ExtraspecialMinusTwo n := by
  cases n with
  | zero => omega
  | succ m =>
  have hm : 2 ≤ m := by omega
  let emb := shiftSucc m
  let ι := CommutingTorsionPi1.map (d := 2) emb
  let k₀ : Fin m := ⟨0, by omega⟩; let k₁ : Fin m := ⟨1, by omega⟩
  have hk₀₁ : k₀ ≠ k₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [k₀, k₁] at this; omega
  let Z := ι (CommutingTorsionPi1.of (ExtraspecialPlus.centralGen 2 m)
    (ExtraspecialPlus.centralGen_sq_two m))
  let Xp : Fin m → CommutingTorsionPi1 2 (ExtraspecialMinusTwo (m + 1)) :=
    fun k ↦ ι (CommutingTorsionPi1.of (ExtraspecialPlus.xGen 2 k) (ExtraspecialPlus.xGen_sq_two k))
  let Yp : Fin m → CommutingTorsionPi1 2 (ExtraspecialMinusTwo (m + 1)) :=
    fun k ↦ ι (CommutingTorsionPi1.of (ExtraspecialPlus.yGen 2 k) (ExtraspecialPlus.yGen_sq_two k))
  have h10_ne : ((1 : ZMod 2), (0 : ZMod 2)) ≠ 0 := by decide
  have h01_ne : ((0 : ZMod 2), (1 : ZMod 2)) ≠ 0 := by decide
  have h11_ne : ((1 : ZMod 2), (1 : ZMod 2)) ≠ 0 := by decide
  let Gx : Fin m → CommutingTorsionPi1 2 (ExtraspecialMinusTwo (m + 1)) :=
    fun k ↦ CommutingTorsionPi1.of (mixedInv (1, 0) k) (mixedInv_sq h10_ne k)
  let Gy : Fin m → CommutingTorsionPi1 2 (ExtraspecialMinusTwo (m + 1)) :=
    fun k ↦ CommutingTorsionPi1.of (mixedInv (0, 1) k) (mixedInv_sq h01_ne k)
  let X₀ := Gx k₀ * (Xp k₀ * Yp k₀)⁻¹
  let Y₀ := Gy k₀ * (Xp k₀ * Yp k₀)⁻¹
  let X : Fin (m + 1) → CommutingTorsionPi1 2 (ExtraspecialMinusTwo (m + 1)) := Fin.cons X₀ Xp
  let Y : Fin (m + 1) → CommutingTorsionPi1 2 (ExtraspecialMinusTwo (m + 1)) := Fin.cons Y₀ Yp
  have hsne : ∀ {r : ℕ} {i j : Fin r}, j ≠ i → ∀ b : ZMod 2 × ZMod 2,
      Pi.single (M := fun _ ↦ ZMod 2 × ZMod 2) i b j = 0 :=
    fun h b ↦ Pi.single_eq_of_ne (M := fun _ ↦ ZMod 2 × ZMod 2) h b
  have hZ2 : Z ^ 2 = 1 := by
    dsimp [Z]; rw [← map_pow, CommutingTorsionPi1.of_pow_eq_one, map_one]
  have hXp2 : ∀ k, Xp k ^ 2 = 1 := fun k ↦ by
    dsimp [Xp]; rw [← map_pow, CommutingTorsionPi1.of_pow_eq_one, map_one]
  have hYp2 : ∀ k, Yp k ^ 2 = 1 := fun k ↦ by
    dsimp [Yp]; rw [← map_pow, CommutingTorsionPi1.of_pow_eq_one, map_one]
  have hzc_plus : ∀ g : ExtraspecialPlus 2 m, Commute (ExtraspecialPlus.centralGen 2 m) g :=
    fun g ↦ (Subgroup.mem_center_iff.mp ExtraspecialPlus.centralGen_mem_center g).symm
  have hZXp : ∀ k, Commute Z (Xp k) := fun k ↦
    (CommutingTorsionPi1.commute_of _ _ (hzc_plus _)).map ι
  have hZYp : ∀ k, Commute Z (Yp k) := fun k ↦
    (CommutingTorsionPi1.commute_of _ _ (hzc_plus _)).map ι
  have hXXp : ∀ i j, Commute (Xp i) (Xp j) := fun i j ↦
    (CommutingTorsionPi1.commute_of _ _ (ExtraspecialPlus.commute_xGen_xGen i j)).map ι
  have hYYp : ∀ i j, Commute (Yp i) (Yp j) := fun i j ↦
    (CommutingTorsionPi1.commute_of _ _ (ExtraspecialPlus.commute_yGen_yGen i j)).map ι
  have hXYp_ne : ∀ {i j}, i ≠ j → Commute (Xp i) (Yp j) := fun hij ↦
    (CommutingTorsionPi1.commute_of _ _ (ExtraspecialPlus.commute_xGen_yGen_of_ne hij)).map ι
  have hcomm_XYp : ∀ k, ⁅Xp k, Yp k⁆ = Z := fun k ↦ by
    obtain ⟨j, hjk⟩ : ∃ j : Fin m, j ≠ k :=
      if hk : k.1 = 0 then
        ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
      else ⟨⟨0, by omega⟩, fun h ↦ hk (congrArg Fin.val h).symm⟩
    dsimp [Xp, Yp, Z]; rw [← map_commutatorElement]
    exact congrArg ι (ExtraspecialPlus.mermin_peres_plus_two hjk (ExtraspecialPlus.xGen_sq_two j)
      (ExtraspecialPlus.yGen_sq_two j) (ExtraspecialPlus.xGen_sq_two k)
      (ExtraspecialPlus.yGen_sq_two k) (ExtraspecialPlus.centralGen_sq_two m))
  have hXYp_sq : ∀ k, (Xp k * Yp k) ^ 2 = Z := fun k ↦ by
    have hsw : Yp k * Xp k = Z * (Xp k * Yp k) := by
      have h := mul_pow_swap_of_commute (x := Xp k) (y := Yp k)
        (by rw [hcomm_XYp k]; exact hZXp k) 1
      have hZinv : Z⁻¹ = Z := inv_eq_of_mul_eq_one_right (by rwa [← sq])
      simpa [hcomm_XYp k, hZinv] using h
    calc (Xp k * Yp k) ^ 2 = Xp k * (Yp k * Xp k) * Yp k := by rw [sq]; group
      _ = Z * (Xp k ^ 2 * Yp k ^ 2) := by
          rw [hsw, ← mul_assoc (Xp k) Z, (hZXp k).symm.eq, sq (Xp k), sq (Yp k)]; group
      _ = Z := by rw [hXp2 k, hYp2 k, mul_one, mul_one]
  have hXYp_inv : ∀ k, (Xp k * Yp k)⁻¹ = Z * (Xp k * Yp k) := fun k ↦
    inv_eq_of_mul_eq_one_right <| by
      calc (Xp k * Yp k) * (Z * (Xp k * Yp k)) = Z * (Xp k * Yp k) ^ 2 := by
            rw [← mul_assoc, ((hZXp k).mul_right (hZYp k)).symm.eq, sq]; group
        _ = 1 := by rw [hXYp_sq k, ← sq, hZ2]
  have hmixed_prod : ∀ {u : ZMod 2 × ZMod 2} (hu : u ≠ 0) {i j : Fin m} (hij : i ≠ j),
      CommutingTorsionPi1.of (d := 2) (mixedInv u i) (mixedInv_sq hu i) *
        CommutingTorsionPi1.of (mixedInv u j) (mixedInv_sq hu j) =
        Z * (Xp i * Yp i) * (Xp j * Yp j) := fun {u} hu {i j} hij ↦ by
    have hc : Commute (mixedInv u i) (mixedInv u j) := by
      rw [commute_iff, stdSympBilin_apply, Fin.sum_univ_succ]; simp only [mixedInv_vec,
        Fin.cons_zero, Fin.cons_succ]
      rw [Finset.sum_eq_zero fun k _ ↦ by
        by_cases hki : k = i
        · subst hki; simp [hsne hij]
        · simp [hsne hki]]; ring
    let u₁ := ExtraspecialPlus.xGen 2 i * ExtraspecialPlus.xGen 2 j
    let u₂ := ExtraspecialPlus.yGen 2 i * ExtraspecialPlus.yGen 2 j
    have hu₁_sq : u₁ ^ 2 = 1 := ((ExtraspecialPlus.commute_xGen_xGen i j).mul_pow 2).trans
      (by rw [ExtraspecialPlus.xGen_sq_two, ExtraspecialPlus.xGen_sq_two, one_mul])
    have hu₂_sq : u₂ ^ 2 = 1 := ((ExtraspecialPlus.commute_yGen_yGen i j).mul_pow 2).trans
      (by rw [ExtraspecialPlus.yGen_sq_two, ExtraspecialPlus.yGen_sq_two, one_mul])
    have hcu : Commute u₁ u₂ := by
      rw [ExtraspecialPlus.commute_iff, stdSympBilin_def]
      simp only [u₁, u₂, ExtraspecialPlus.mul_vec, ExtraspecialPlus.xGen_vec,
        ExtraspecialPlus.yGen_vec, symplecticCocycle_add_left, symplecticCocycle_add_right,
        symplecticCocycle_single_ne hij, symplecticCocycle_single_ne hij.symm,
        symplecticCocycle_single_self]; decide
    have hu12_sq : (u₁ * u₂) ^ 2 = 1 := (hcu.mul_pow 2).trans (by rw [hu₁_sq, hu₂_sq, one_mul])
    have hemb_eq : mixedInv u i * mixedInv u j =
        emb (ExtraspecialPlus.centralGen 2 m * (u₁ * u₂)) := by
      refine ExtraspecialMinusTwo.ext (funext fun r ↦ ?_) ?_
      · refine Fin.cases ?_ (fun k ↦ ?_) r
        · simp only [mul_vec, mixedInv_vec, emb, shiftSucc_vec, Pi.add_apply, Fin.cons_zero]
          exact Prod.ext (CharTwo.add_self_eq_zero u.1) (CharTwo.add_self_eq_zero u.2)
        · simp only [mul_vec, mixedInv_vec, emb, shiftSucc_vec, u₁, u₂, ExtraspecialPlus.mul_vec,
            ExtraspecialPlus.centralGen_vec, ExtraspecialPlus.xGen_vec, ExtraspecialPlus.yGen_vec,
            Pi.add_apply, Fin.cons_succ, zero_add]
          by_cases hki : k = i
          · subst hki; simp only [Pi.single_eq_same, hsne hij]; decide
          · by_cases hkj : k = j
            · subst hkj; simp only [Pi.single_eq_same, hsne hki]; decide
            · simp [hsne hki, hsne hkj]
      · have h0 : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 := rfl
        simp only [mul_z, mixedInv_z, mixedInv_vec, minusTwoCocycle_def, Nat.succ_pos m,
          ↓reduceDIte, h0, Fin.cons_zero, symplecticCocycle_def, Fin.sum_univ_succ, Fin.cons_succ]
        rw [show (∑ x : Fin m, (Pi.single (M := fun _ ↦ ZMod 2 × ZMod 2) i (1, 1) x).1 *
            (Pi.single (M := fun _ ↦ ZMod 2 × ZMod 2) j (1, 1) x).2) = 0 by
          rw [← symplecticCocycle_def, symplecticCocycle_single_ne hij]]
        simp only [emb, shiftSucc_z, u₁, u₂, ExtraspecialPlus.mul_z, ExtraspecialPlus.mul_vec,
          ExtraspecialPlus.centralGen_z, ExtraspecialPlus.centralGen_vec, ExtraspecialPlus.xGen_z,
          ExtraspecialPlus.yGen_z, ExtraspecialPlus.xGen_vec, ExtraspecialPlus.yGen_vec,
          symplecticCocycle_zero_left, symplecticCocycle_add_left, symplecticCocycle_add_right,
          symplecticCocycle_single_ne hij, symplecticCocycle_single_ne hij.symm,
          symplecticCocycle_single_self]
        rcases zmod_two_eq_zero_or_one u.1 with a | a <;>
          rcases zmod_two_eq_zero_or_one u.2 with b | b
        · exact absurd (Prod.ext a b) hu
        · simp only [a, b]; decide
        · simp only [a, b]; decide
        · simp only [a, b]; decide
    have hmap_rhs : ι (CommutingTorsionPi1.of (ExtraspecialPlus.centralGen 2 m * (u₁ * u₂))
        (((hzc_plus _).mul_pow 2).trans
          (by rw [ExtraspecialPlus.centralGen_sq_two, hu12_sq, one_mul]))) =
        Z * (Xp i * Xp j) * (Yp i * Yp j) := by
      rw [← CommutingTorsionPi1.of_mul_of_commute (ExtraspecialPlus.centralGen_sq_two m)
          hu12_sq (hzc_plus _),
        ← CommutingTorsionPi1.of_mul_of_commute hu₁_sq hu₂_sq hcu,
        ← CommutingTorsionPi1.of_mul_of_commute (ExtraspecialPlus.xGen_sq_two i)
          (ExtraspecialPlus.xGen_sq_two j) (ExtraspecialPlus.commute_xGen_xGen i j),
        ← CommutingTorsionPi1.of_mul_of_commute (ExtraspecialPlus.yGen_sq_two i)
          (ExtraspecialPlus.yGen_sq_two j) (ExtraspecialPlus.commute_yGen_yGen i j)]
      simp only [map_mul, Z, Xp, Yp, mul_assoc]
    have hlhs : CommutingTorsionPi1.of (d := 2) (mixedInv u i) (mixedInv_sq hu i) *
        CommutingTorsionPi1.of (mixedInv u j) (mixedInv_sq hu j) =
        Z * (Xp i * Xp j) * (Yp i * Yp j) := by
      rw [CommutingTorsionPi1.of_mul_of_commute _ _ hc, ← hmap_rhs,
        CommutingTorsionPi1.map_of]; congr 1
    rw [hlhs, show Z * (Xp i * Xp j) * (Yp i * Yp j) = Z * Xp i * (Xp j * Yp i) * Yp j by group,
      (hXYp_ne hij.symm).eq]; group
  have hGx_eq : ∀ k : Fin m, Gx k = X₀ * (Xp k * Yp k) := fun k ↦ by
    by_cases hk : k = k₀
    · subst hk; dsimp [X₀]; group
    · have hp := hmixed_prod h10_ne (Ne.symm hk)
      calc Gx k = Gx k₀ ^ 2 * Gx k := by
            rw [CommutingTorsionPi1.of_pow_eq_one, one_mul]
        _ = Gx k₀ * (Z * (Xp k₀ * Yp k₀) * (Xp k * Yp k)) := by rw [sq, mul_assoc, hp]
        _ = X₀ * (Xp k * Yp k) := by dsimp [X₀]; rw [hXYp_inv k₀]; group
  have hGy_eq : ∀ k : Fin m, Gy k = Y₀ * (Xp k * Yp k) := fun k ↦ by
    by_cases hk : k = k₀
    · subst hk; dsimp [Y₀]; group
    · have hp := hmixed_prod h01_ne (Ne.symm hk)
      calc Gy k = Gy k₀ ^ 2 * Gy k := by
            rw [CommutingTorsionPi1.of_pow_eq_one, one_mul]
        _ = Gy k₀ * (Z * (Xp k₀ * Yp k₀) * (Xp k * Yp k)) := by rw [sq, mul_assoc, hp]
        _ = Y₀ * (Xp k * Yp k) := by dsimp [Y₀]; rw [hXYp_inv k₀]; group
  have hX₀_k₁ : X₀ = Gx k₁ * (Xp k₁ * Yp k₁)⁻¹ := by rw [hGx_eq k₁]; group
  have hY₀_k₁ : Y₀ = Gy k₁ * (Xp k₁ * Yp k₁)⁻¹ := by rw [hGy_eq k₁]; group
  have hmixed_comm_Xp : ∀ {u} (hu : u ≠ 0) {k j : Fin m}, k ≠ j →
      Commute (CommutingTorsionPi1.of (d := 2) (mixedInv u k) (mixedInv_sq hu k)) (Xp j) :=
    fun {u} hu {k j} hkj ↦ by
      have hc : Commute (mixedInv u k) (emb (ExtraspecialPlus.xGen 2 j)) := by
        rw [commute_iff, stdSympBilin_apply, Fin.sum_univ_succ]
        simp only [mixedInv_vec, emb, shiftSucc_vec, Fin.cons_zero, Fin.cons_succ,
          ExtraspecialPlus.xGen_vec]
        rw [Finset.sum_eq_zero fun r _ ↦ by
          by_cases hrk : r = k
          · subst hrk; simp [hsne hkj]
          · simp [hsne hrk]]; simp
      dsimp [Xp, ι]; rw [CommutingTorsionPi1.map_of]; exact CommutingTorsionPi1.commute_of _ _ hc
  have hmixed_comm_Yp : ∀ {u} (hu : u ≠ 0) {k j : Fin m}, k ≠ j →
      Commute (CommutingTorsionPi1.of (d := 2) (mixedInv u k) (mixedInv_sq hu k)) (Yp j) :=
    fun {u} hu {k j} hkj ↦ by
      have hc : Commute (mixedInv u k) (emb (ExtraspecialPlus.yGen 2 j)) := by
        rw [commute_iff, stdSympBilin_apply, Fin.sum_univ_succ]
        simp only [mixedInv_vec, emb, shiftSucc_vec, Fin.cons_zero, Fin.cons_succ,
          ExtraspecialPlus.yGen_vec]
        rw [Finset.sum_eq_zero fun r _ ↦ by
          by_cases hrk : r = k
          · subst hrk; simp [hsne hkj]
          · simp [hsne hrk]]; simp
      dsimp [Yp, ι]; rw [CommutingTorsionPi1.map_of]; exact CommutingTorsionPi1.commute_of _ _ hc
  have hX₀Xp : ∀ j, Commute X₀ (Xp j) := fun j ↦ by
    by_cases hj : j = k₀
    · rw [hj, hX₀_k₁]; exact (hmixed_comm_Xp h10_ne hk₀₁.symm).mul_left
        ((hXXp k₁ k₀).mul_left (hXYp_ne hk₀₁).symm).inv_left
    · exact (hmixed_comm_Xp h10_ne (Ne.symm hj)).mul_left
        ((hXXp k₀ j).mul_left (hXYp_ne hj).symm).inv_left
  have hX₀Yp : ∀ j, Commute X₀ (Yp j) := fun j ↦ by
    by_cases hj : j = k₀
    · rw [hj, hX₀_k₁]; exact (hmixed_comm_Yp h10_ne hk₀₁.symm).mul_left
        ((hXYp_ne hk₀₁.symm).mul_left (hYYp k₁ k₀)).inv_left
    · exact (hmixed_comm_Yp h10_ne (Ne.symm hj)).mul_left
        ((hXYp_ne (Ne.symm hj)).mul_left (hYYp k₀ j)).inv_left
  have hY₀Xp : ∀ j, Commute Y₀ (Xp j) := fun j ↦ by
    by_cases hj : j = k₀
    · rw [hj, hY₀_k₁]; exact (hmixed_comm_Xp h01_ne hk₀₁.symm).mul_left
        ((hXXp k₁ k₀).mul_left (hXYp_ne hk₀₁).symm).inv_left
    · exact (hmixed_comm_Xp h01_ne (Ne.symm hj)).mul_left
        ((hXXp k₀ j).mul_left (hXYp_ne hj).symm).inv_left
  have hY₀Yp : ∀ j, Commute Y₀ (Yp j) := fun j ↦ by
    by_cases hj : j = k₀
    · rw [hj, hY₀_k₁]; exact (hmixed_comm_Yp h01_ne hk₀₁.symm).mul_left
        ((hXYp_ne hk₀₁.symm).mul_left (hYYp k₁ k₀)).inv_left
    · exact (hmixed_comm_Yp h01_ne (Ne.symm hj)).mul_left
        ((hXYp_ne (Ne.symm hj)).mul_left (hYYp k₀ j)).inv_left
  have hX₀_sq : X₀ ^ 2 = Z := by
    have h1 : 1 = X₀ ^ 2 * Z := by
      calc (1 : _) = Gx k₀ ^ 2 := (CommutingTorsionPi1.of_pow_eq_one _ _).symm
        _ = (X₀ * (Xp k₀ * Yp k₀)) ^ 2 := by rw [← hGx_eq k₀]
        _ = X₀ ^ 2 * Z := by rw [((hX₀Xp k₀).mul_right (hX₀Yp k₀)).mul_pow 2, hXYp_sq k₀]
    calc X₀ ^ 2 = (X₀ ^ 2 * Z) * Z := by rw [mul_assoc, ← sq Z, hZ2, mul_one]
      _ = Z := by rw [← h1, one_mul]
  have hY₀_sq : Y₀ ^ 2 = Z := by
    have h1 : 1 = Y₀ ^ 2 * Z := by
      calc (1 : _) = Gy k₀ ^ 2 := (CommutingTorsionPi1.of_pow_eq_one _ _).symm
        _ = (Y₀ * (Xp k₀ * Yp k₀)) ^ 2 := by rw [← hGy_eq k₀]
        _ = Y₀ ^ 2 * Z := by rw [((hY₀Xp k₀).mul_right (hY₀Yp k₀)).mul_pow 2, hXYp_sq k₀]
    calc Y₀ ^ 2 = (Y₀ ^ 2 * Z) * Z := by rw [mul_assoc, ← sq Z, hZ2, mul_one]
      _ = Z := by rw [← h1, one_mul]
  have hZX₀ : Commute Z X₀ := by rw [← hX₀_sq]; exact Commute.pow_self X₀ 2
  have hZY₀ : Commute Z Y₀ := by rw [← hY₀_sq]; exact Commute.pow_self Y₀ 2
  have hcomm_X₀Y₀ : ⁅X₀, Y₀⁆ = Z ∧
      ∀ k : Fin m, CommutingTorsionPi1.of (d := 2) (mixedInv (1, 1) k) (mixedInv_sq h11_ne k) ∈
        Subgroup.closure ({Z, 1} ∪ Set.range X ∪ Set.range Y) := by
    let a := mixedInv (1, 0) k₀
    let b := mixedInv (0, 1) k₁ * emb (ExtraspecialPlus.xGen 2 k₀)
    let c := mixedInv (1, 0) k₁ * emb (ExtraspecialPlus.xGen 2 k₀)
    let d := mixedInv (0, 1) k₀
    have hcb : Commute (mixedInv (0, 1) k₁) (emb (ExtraspecialPlus.xGen 2 k₀)) := by
      rw [commute_iff, stdSympBilin_apply, Fin.sum_univ_succ]
      simp only [mixedInv_vec, emb, shiftSucc_vec, Fin.cons_zero, Fin.cons_succ,
        ExtraspecialPlus.xGen_vec]
      rw [Finset.sum_eq_zero fun r _ ↦ by
        by_cases hr : r = k₁
        · subst hr; simp [hsne hk₀₁.symm]
        · simp [hsne hr]]; simp
    have hcc : Commute (mixedInv (1, 0) k₁) (emb (ExtraspecialPlus.xGen 2 k₀)) := by
      rw [commute_iff, stdSympBilin_apply, Fin.sum_univ_succ]
      simp only [mixedInv_vec, emb, shiftSucc_vec, Fin.cons_zero, Fin.cons_succ,
        ExtraspecialPlus.xGen_vec]
      rw [Finset.sum_eq_zero fun r _ ↦ by
        by_cases hr : r = k₁
        · subst hr; simp [hsne hk₀₁.symm]
        · simp [hsne hr]]; simp
    have hb_sq : b ^ 2 = 1 := (hcb.mul_pow 2).trans (by
      rw [mixedInv_sq h01_ne, ← map_pow, ExtraspecialPlus.xGen_sq_two, map_one, one_mul])
    have hc_sq : c ^ 2 = 1 := (hcc.mul_pow 2).trans (by
      rw [mixedInv_sq h10_ne, ← map_pow, ExtraspecialPlus.xGen_sq_two, map_one, one_mul])
    have hcab : Commute a b := by
      rw [commute_iff, stdSympBilin_apply, Fin.sum_univ_succ]
      simp only [a, b, mul_vec, mixedInv_vec, emb, shiftSucc_vec, ExtraspecialPlus.xGen_vec,
        Pi.add_apply, Fin.cons_zero, Fin.cons_succ]
      rw [Finset.sum_eq_single k₀]
      · simp only [Pi.single_eq_same, hsne hk₀₁]; decide
      · intro r _ hr; simp [hsne hr]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    have hcdc : Commute d c := by
      rw [commute_iff, stdSympBilin_apply, Fin.sum_univ_succ]
      simp only [d, c, mul_vec, mixedInv_vec, emb, shiftSucc_vec, ExtraspecialPlus.xGen_vec,
        Pi.add_apply, Fin.cons_zero, Fin.cons_succ]
      rw [Finset.sum_eq_single k₀]
      · simp only [Pi.single_eq_same, hsne hk₀₁]; decide
      · intro r _ hr; simp [hsne hr]
      · intro h; exact absurd (Finset.mem_univ k₀) h
    have hab_dc : a * b = emb (ExtraspecialPlus.centralGen 2 m) * (d * c) := by
      refine ExtraspecialMinusTwo.ext (funext fun r ↦ ?_) ?_
      · refine Fin.cases ?_ (fun k ↦ ?_) r
        · simp only [a, b, c, d, mul_vec, mixedInv_vec, emb, shiftSucc_vec,
            ExtraspecialPlus.centralGen_vec, ExtraspecialPlus.xGen_vec, Pi.add_apply,
            Fin.cons_zero]; decide
        · simp only [a, b, c, d, mul_vec, mixedInv_vec, emb, shiftSucc_vec,
            ExtraspecialPlus.centralGen_vec, ExtraspecialPlus.xGen_vec, Pi.add_apply,
            Fin.cons_succ]
          ext <;> simp
      · have h0 : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 := rfl
        have hb_z : b.z = 0 := by
          simp only [b, mul_z, mixedInv_z, emb, shiftSucc_z, ExtraspecialPlus.xGen_z,
            minusTwoCocycle_def, Nat.succ_pos m, ↓reduceDIte, h0, mixedInv_vec, shiftSucc_vec,
            Fin.cons_zero, symplecticCocycle_def, Fin.sum_univ_succ, Fin.cons_succ,
            ExtraspecialPlus.xGen_vec]
          rw [← symplecticCocycle_def, symplecticCocycle_single_ne hk₀₁.symm]; decide
        have hc_z : c.z = 0 := by
          simp only [c, mul_z, mixedInv_z, emb, shiftSucc_z, ExtraspecialPlus.xGen_z,
            minusTwoCocycle_def, Nat.succ_pos m, ↓reduceDIte, h0, mixedInv_vec, shiftSucc_vec,
            Fin.cons_zero, symplecticCocycle_def, Fin.sum_univ_succ, Fin.cons_succ,
            ExtraspecialPlus.xGen_vec]
          rw [← symplecticCocycle_def, symplecticCocycle_single_ne hk₀₁.symm]; decide
        simp only [mul_z, hb_z, hc_z, a, d, mixedInv_z, emb, shiftSucc_centralGen, centralGen_z,
          centralGen_vec, minusTwoCocycle_zero_left]
        simp only [b, c, mul_vec, mixedInv_vec, emb, shiftSucc_vec, ExtraspecialPlus.xGen_vec,
          minusTwoCocycle_def, Nat.succ_pos m, ↓reduceDIte, h0, Pi.add_apply, Fin.cons_zero,
          symplecticCocycle_def, Fin.sum_univ_succ, Fin.cons_succ]
        have hs1 : (∑ x : Fin m, (Pi.single (M := fun _ ↦ ZMod 2 × ZMod 2) k₀ (1, 1) x).1 *
            (Pi.single (M := fun _ ↦ ZMod 2 × ZMod 2) k₁ (1, 1) x +
              Pi.single (M := fun _ ↦ ZMod 2 × ZMod 2) k₀ (1, 0) x).2) = 0 := by
          change symplecticCocycle 2 m (Pi.single k₀ (1, 1))
            (Pi.single k₁ (1, 1) + Pi.single k₀ (1, 0)) = 0
          rw [symplecticCocycle_add_right, symplecticCocycle_single_ne hk₀₁,
            symplecticCocycle_single_self]; decide
        rw [hs1]; decide
    have hZc_minus : ∀ g : ExtraspecialMinusTwo (m + 1),
        Commute (emb (ExtraspecialPlus.centralGen 2 m)) g := fun g ↦ by
      rw [show emb (ExtraspecialPlus.centralGen 2 m) = centralGen (m + 1) from
        shiftSucc_centralGen m]
      exact (Subgroup.mem_center_iff.mp centralGen_mem_center g).symm
    have hof_b : CommutingTorsionPi1.of (d := 2) b hb_sq = Gy k₁ * Xp k₀ := by
      dsimp [b, Gy, Xp, ι]; rw [CommutingTorsionPi1.map_of,
        CommutingTorsionPi1.of_mul_of_commute _ _ hcb]
    have hof_c : CommutingTorsionPi1.of (d := 2) c hc_sq = Gx k₁ * Xp k₀ := by
      dsimp [c, Gx, Xp, ι]; rw [CommutingTorsionPi1.map_of,
        CommutingTorsionPi1.of_mul_of_commute _ _ hcc]
    have hrel_ab : Gx k₀ * (Gy k₁ * Xp k₀) = Z * (Gy k₀ * (Gx k₁ * Xp k₀)) := by
      have hl : Gx k₀ * (Gy k₁ * Xp k₀) =
          CommutingTorsionPi1.of (d := 2) (a * b)
            ((hcab.mul_pow 2).trans (by rw [mixedInv_sq h10_ne, hb_sq, one_mul])) := by
        rw [← hof_b, CommutingTorsionPi1.of_mul_of_commute _ _ hcab]
      have hdc_sq : (d * c) ^ 2 = 1 :=
        (hcdc.mul_pow 2).trans (by rw [mixedInv_sq h01_ne, hc_sq, one_mul])
      have hr : Z * (Gy k₀ * (Gx k₁ * Xp k₀)) =
          CommutingTorsionPi1.of (d := 2) (emb (ExtraspecialPlus.centralGen 2 m) * (d * c))
            (((hZc_minus _).mul_pow 2).trans (by
              rw [← map_pow, ExtraspecialPlus.centralGen_sq_two, map_one, hdc_sq, one_mul])) := by
        dsimp [Z, ι]; rw [CommutingTorsionPi1.map_of, ← hof_c,
          CommutingTorsionPi1.of_mul_of_commute _ _ hcdc,
          CommutingTorsionPi1.of_mul_of_commute _ _ (hZc_minus _)]
      rw [hl, hr]; congr 1
    have htriple : Xp k₀ * Yp k₀ * Xp k₀ = Z * Yp k₀ := by
      have hsw : Yp k₀ * Xp k₀ = Z * (Xp k₀ * Yp k₀) := by
        have h := mul_pow_swap_of_commute (x := Xp k₀) (y := Yp k₀)
          (by rw [hcomm_XYp k₀]; exact hZXp k₀) 1
        have hZinv : Z⁻¹ = Z := inv_eq_of_mul_eq_one_right (by rwa [← sq])
        simpa [hcomm_XYp k₀, hZinv] using h
      calc Xp k₀ * Yp k₀ * Xp k₀ = Xp k₀ * (Yp k₀ * Xp k₀) := by group
        _ = Z * (Xp k₀ ^ 2 * Yp k₀) := by
          rw [hsw, ← mul_assoc (Xp k₀) Z, (hZXp k₀).symm.eq, sq (Xp k₀)]; group
        _ = Z * Yp k₀ := by rw [hXp2 k₀, one_mul]
    have hcomm0 : ⁅X₀, Y₀⁆ = Z := by
      let tail := Yp k₀ * (Xp k₁ * Yp k₁)
      have hlhs_exp : Gx k₀ * (Gy k₁ * Xp k₀) = Z * (X₀ * Y₀) * tail := by
        rw [hGx_eq k₀, hGy_eq k₁]
        have hcY₀ : Commute (Xp k₀ * Yp k₀) Y₀ := ((hY₀Xp k₀).mul_right (hY₀Yp k₀)).symm
        have hc10 : Commute (Xp k₁ * Yp k₁) (Xp k₀) :=
          (hXXp k₁ k₀).mul_left (hXYp_ne hk₀₁).symm
        calc (X₀ * (Xp k₀ * Yp k₀)) * ((Y₀ * (Xp k₁ * Yp k₁)) * Xp k₀)
            = X₀ * ((Xp k₀ * Yp k₀) * Y₀) * ((Xp k₁ * Yp k₁) * Xp k₀) := by group
          _ = X₀ * Y₀ * (Xp k₀ * Yp k₀ * Xp k₀) * (Xp k₁ * Yp k₁) := by
            rw [hcY₀.eq, hc10.eq]; group
          _ = Z * (X₀ * Y₀) * tail := by
            rw [htriple, ← mul_assoc (X₀ * Y₀) Z, (hZX₀.mul_right hZY₀).symm.eq]
            dsimp [tail]; group
      have hrhs_exp : Z * (Gy k₀ * (Gx k₁ * Xp k₀)) = (Y₀ * X₀) * tail := by
        rw [hGy_eq k₀, hGx_eq k₁]
        have hcX₀ : Commute (Xp k₀ * Yp k₀) X₀ := ((hX₀Xp k₀).mul_right (hX₀Yp k₀)).symm
        have hc10 : Commute (Xp k₁ * Yp k₁) (Xp k₀) :=
          (hXXp k₁ k₀).mul_left (hXYp_ne hk₀₁).symm
        calc Z * ((Y₀ * (Xp k₀ * Yp k₀)) * ((X₀ * (Xp k₁ * Yp k₁)) * Xp k₀))
            = Z * (Y₀ * ((Xp k₀ * Yp k₀) * X₀) * ((Xp k₁ * Yp k₁) * Xp k₀)) := by group
          _ = Z * (Y₀ * X₀ * (Xp k₀ * Yp k₀ * Xp k₀) * (Xp k₁ * Yp k₁)) := by
            rw [hcX₀.eq, hc10.eq]; group
          _ = Z ^ 2 * (Y₀ * X₀) * tail := by
            rw [htriple, ← mul_assoc (Y₀ * X₀) Z, (hZY₀.mul_right hZX₀).symm.eq, sq]
            dsimp [tail]; group
          _ = (Y₀ * X₀) * tail := by rw [hZ2, one_mul]
      have hZX₀Y₀ : Z * (X₀ * Y₀) = Y₀ * X₀ :=
        mul_right_cancel (hlhs_exp.symm.trans (hrel_ab.trans hrhs_exp))
      rw [commutatorElement_def]
      calc X₀ * Y₀ * X₀⁻¹ * Y₀⁻¹ = (X₀ * Y₀) * (Y₀ * X₀)⁻¹ := by group
        _ = (X₀ * Y₀) * (Z * (X₀ * Y₀))⁻¹ := by rw [hZX₀Y₀]
        _ = Z⁻¹ := by group
        _ = Z := inv_eq_of_mul_eq_one_right (by rwa [← sq])
    refine ⟨hcomm0, fun k ↦ ?_⟩
    let H := Subgroup.closure ({Z, (1 : CommutingTorsionPi1 2 (ExtraspecialMinusTwo (m + 1)))} ∪
      Set.range X ∪ Set.range Y)
    have hZ_H : Z ∈ H := Subgroup.subset_closure (Or.inl (Or.inl (Set.mem_insert _ _)))
    have hX0_H : X₀ ∈ H := Subgroup.subset_closure (Or.inl (Or.inr ⟨0, rfl⟩))
    have hY0_H : Y₀ ∈ H := Subgroup.subset_closure (Or.inr ⟨0, rfl⟩)
    have hXp_H : ∀ j, Xp j ∈ H := fun j ↦ Subgroup.subset_closure (Or.inl (Or.inr ⟨j.succ, rfl⟩))
    have hYp_H : ∀ j, Yp j ∈ H := fun j ↦ Subgroup.subset_closure (Or.inr ⟨j.succ, rfl⟩)
    have hGz_k₁ : CommutingTorsionPi1.of (d := 2) (mixedInv (1, 1) k₁)
        (mixedInv_sq h11_ne k₁) ∈ H := by
      let gz := mixedInv (1, 1) k₁
      have hc_gzy : Commute gz (emb (ExtraspecialPlus.yGen 2 k₀)) := by
        rw [commute_iff, stdSympBilin_apply, Fin.sum_univ_succ]
        simp only [gz, mixedInv_vec, emb, shiftSucc_vec, Fin.cons_zero, Fin.cons_succ,
          ExtraspecialPlus.yGen_vec]
        rw [Finset.sum_eq_zero fun r _ ↦ by
          by_cases hr : r = k₁
          · subst hr; simp [hsne hk₀₁.symm]
          · simp [hsne hr]]; simp
      have hvec_eq : (a * b).vec = (gz * emb (ExtraspecialPlus.yGen 2 k₀)).vec := by
        funext r; refine Fin.cases ?_ (fun j ↦ ?_) r
        · simp only [a, b, gz, mul_vec, mixedInv_vec, emb, shiftSucc_vec, Pi.add_apply,
            Fin.cons_zero]; decide
        · simp only [a, b, gz, mul_vec, mixedInv_vec, emb, shiftSucc_vec, ExtraspecialPlus.xGen_vec,
            ExtraspecialPlus.yGen_vec, Pi.add_apply, Fin.cons_succ]
          by_cases hj0 : j = k₀
          · subst hj0; simp only [Pi.single_eq_same, hsne hk₀₁]; decide
          · by_cases hj1 : j = k₁
            · subst hj1; simp only [Pi.single_eq_same, hsne hj0]; decide
            · simp [hsne hj0, hsne hj1]
      let rhs := gz * emb (ExtraspecialPlus.yGen 2 k₀)
      have hrhs_sq : rhs ^ 2 = 1 := (hc_gzy.mul_pow 2).trans (by
        rw [mixedInv_sq h11_ne, ← map_pow, ExtraspecialPlus.yGen_sq_two, map_one, one_mul])
      have hab_sq : (a * b) ^ 2 = 1 :=
        (hcab.mul_pow 2).trans (by rw [mixedInv_sq h10_ne, hb_sq, one_mul])
      have hab_H : CommutingTorsionPi1.of (d := 2) (a * b) hab_sq ∈ H := by
        rw [← CommutingTorsionPi1.of_mul_of_commute (mixedInv_sq h10_ne k₀) hb_sq hcab]
        have hGx0 : Gx k₀ ∈ H := by
          rw [hGx_eq k₀]; exact mul_mem hX0_H (mul_mem (hXp_H k₀) (hYp_H k₀))
        have hGy1 : Gy k₁ ∈ H := by
          rw [hGy_eq k₁]; exact mul_mem hY0_H (mul_mem (hXp_H k₁) (hYp_H k₁))
        rw [hof_b]; exact mul_mem hGx0 (mul_mem hGy1 (hXp_H k₀))
      have hrhs_H : CommutingTorsionPi1.of (d := 2) rhs hrhs_sq ∈ H := by
        rcases zmod_two_eq_zero_or_one ((a * b).z - rhs.z) with hdz | hdz
        · have heq : rhs = a * b :=
            ExtraspecialMinusTwo.ext hvec_eq.symm (sub_eq_zero.mp hdz).symm
          have hof_eq : CommutingTorsionPi1.of (d := 2) rhs hrhs_sq =
              CommutingTorsionPi1.of (a * b) hab_sq := by congr 1
          rw [hof_eq]; exact hab_H
        · have hsub1 : ∀ u v : ZMod 2, u - v = 1 → v = 1 + u := by decide
          have heq : rhs = emb (ExtraspecialPlus.centralGen 2 m) * (a * b) := by
            refine ExtraspecialMinusTwo.ext ?_ ?_
            · change rhs.vec = (shiftSucc m (ExtraspecialPlus.centralGen 2 m) * (a * b)).vec
              rw [shiftSucc_centralGen]
              conv_rhs => rw [ExtraspecialMinusTwo.mul_vec, centralGen_vec, zero_add]
              exact hvec_eq.symm
            · change rhs.z = (shiftSucc m (ExtraspecialPlus.centralGen 2 m) * (a * b)).z
              rw [shiftSucc_centralGen]
              conv_rhs =>
                rw [ExtraspecialMinusTwo.mul_z, centralGen_z, centralGen_vec,
                  minusTwoCocycle_zero_left, add_zero]
              exact hsub1 (a * b).z rhs.z hdz
          have hprod_H : Z * CommutingTorsionPi1.of (d := 2) (a * b) hab_sq ∈ H :=
            mul_mem hZ_H hab_H
          dsimp [Z, ι] at hprod_H
          rw [CommutingTorsionPi1.map_of,
            CommutingTorsionPi1.of_mul_of_commute _ hab_sq (hZc_minus _)] at hprod_H
          have hof_eq : CommutingTorsionPi1.of (d := 2) rhs hrhs_sq =
              CommutingTorsionPi1.of (emb (ExtraspecialPlus.centralGen 2 m) * (a * b))
                (((hZc_minus (a * b)).mul_pow 2).trans
                  (by rw [← map_pow, ExtraspecialPlus.centralGen_sq_two, map_one, hab_sq,
                    one_mul])) := by congr 1
          rw [hof_eq]; exact hprod_H
      have hdecomp : CommutingTorsionPi1.of (d := 2) rhs hrhs_sq =
          CommutingTorsionPi1.of gz (mixedInv_sq h11_ne k₁) * Yp k₀ := by
        dsimp [rhs, Yp, ι]; rw [CommutingTorsionPi1.map_of,
          ← CommutingTorsionPi1.of_mul_of_commute _ _ hc_gzy]
      rw [hdecomp] at hrhs_H
      have hmul := mul_mem hrhs_H (hYp_H k₀)
      rwa [mul_assoc, ← sq, hYp2 k₀, mul_one] at hmul
    by_cases hk1 : k = k₁
    · subst hk1; exact hGz_k₁
    · have hp := hmixed_prod h11_ne (Ne.symm hk1)
      have hGzk : CommutingTorsionPi1.of (d := 2) (mixedInv (1, 1) k) (mixedInv_sq h11_ne k) =
          CommutingTorsionPi1.of (mixedInv (1, 1) k₁) (mixedInv_sq h11_ne k₁) *
            (Z * (Xp k₁ * Yp k₁) * (Xp k * Yp k)) := by
        calc CommutingTorsionPi1.of (d := 2) (mixedInv (1, 1) k) (mixedInv_sq h11_ne k)
            = CommutingTorsionPi1.of (d := 2) (mixedInv (1, 1) k₁) (mixedInv_sq h11_ne k₁) ^ 2 *
                CommutingTorsionPi1.of (mixedInv (1, 1) k) (mixedInv_sq h11_ne k) := by
              rw [CommutingTorsionPi1.of_pow_eq_one, one_mul]
          _ = CommutingTorsionPi1.of (mixedInv (1, 1) k₁) (mixedInv_sq h11_ne k₁) *
                (Z * (Xp k₁ * Yp k₁) * (Xp k * Yp k)) := by rw [sq, mul_assoc, hp]
      rw [hGzk]
      exact mul_mem hGz_k₁ (mul_mem (mul_mem hZ_H (mul_mem (hXp_H k₁) (hYp_H k₁)))
        (mul_mem (hXp_H k) (hYp_H k)))
  have hgen_mem : ∀ (g : ExtraspecialMinusTwo (m + 1)) (hg : g ^ 2 = 1),
      CommutingTorsionPi1.of g hg ∈ Subgroup.closure ({Z, 1} ∪ Set.range X ∪ Set.range Y) := by
    let H := Subgroup.closure ({Z, (1 : CommutingTorsionPi1 2 (ExtraspecialMinusTwo (m + 1)))} ∪
      Set.range X ∪ Set.range Y)
    have hZ_H : Z ∈ H := Subgroup.subset_closure (Or.inl (Or.inl (Set.mem_insert _ _)))
    have hX0_H : X₀ ∈ H := Subgroup.subset_closure (Or.inl (Or.inr ⟨0, rfl⟩))
    have hY0_H : Y₀ ∈ H := Subgroup.subset_closure (Or.inr ⟨0, rfl⟩)
    have hXp_H : ∀ j, Xp j ∈ H := fun j ↦ Subgroup.subset_closure (Or.inl (Or.inr ⟨j.succ, rfl⟩))
    have hYp_H : ∀ j, Yp j ∈ H := fun j ↦ Subgroup.subset_closure (Or.inr ⟨j.succ, rfl⟩)
    have hι_H : ∀ x : CommutingTorsionPi1 2 (ExtraspecialPlus 2 m), ι x ∈ H := by
      intro x
      have htop := CommutingTorsionPi1.eq_top_of_forall_of_mem
        (ExtraspecialPlus.of_mem_planeClosure_two (n := m))
      have hx_mem : x ∈ Subgroup.closure (({(CommutingTorsionPi1.of
          (ExtraspecialPlus.centralGen 2 m) (ExtraspecialPlus.centralGen_sq_two m)), 1} :
            Set (CommutingTorsionPi1 2 (ExtraspecialPlus 2 m))) ∪
          Set.range (fun i ↦ CommutingTorsionPi1.of (ExtraspecialPlus.xGen 2 i)
            (ExtraspecialPlus.xGen_sq_two i)) ∪
          Set.range (fun i ↦ CommutingTorsionPi1.of (ExtraspecialPlus.yGen 2 i)
            (ExtraspecialPlus.yGen_sq_two i))) := htop ▸ Subgroup.mem_top x
      refine ((Subgroup.closure_le (H.comap ι)).mpr ?_) hx_mem
      rintro y ((hyZ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · rcases Set.mem_insert_iff.mp hyZ with rfl | hy1
        · exact hZ_H
        · rw [Set.mem_singleton_iff.mp hy1]; exact one_mem _
      · exact hXp_H i
      · exact hYp_H i
    have hvec0 : ∀ (w : ExtraspecialMinusTwo (m + 1)) (hw : w ^ 2 = 1),
        w.vec 0 = 0 → CommutingTorsionPi1.of w hw ∈ H := fun w hw hw0 ↦ by
      let w₀ : ExtraspecialPlus 2 m := ⟨Fin.tail w.vec, w.z⟩
      have hemb_w : emb w₀ = w := ExtraspecialMinusTwo.ext
        (funext fun r ↦ Fin.cases hw0.symm (fun _ ↦ rfl) r) rfl
      have hw₀_sq : w₀ ^ 2 = 1 := by
        have h := congrArg ExtraspecialMinusTwo.z (hemb_w ▸ hw)
        simp only [← map_pow, emb, shiftSucc_z, ExtraspecialPlus.sq_eq_two, one_z] at h
        rw [ExtraspecialPlus.sq_eq_two]; exact ExtraspecialPlus.ext rfl h
      convert hι_H (CommutingTorsionPi1.of w₀ hw₀_sq) using 1
      dsimp [ι]; rw [CommutingTorsionPi1.map_of]; congr 1; exact hemb_w.symm
    intro g hg
    by_cases hg0 : g.vec 0 = 0
    · exact hvec0 g hg hg0
    · have htail_coc : symplecticCocycle 2 m (Fin.tail g.vec) (Fin.tail g.vec) = 1 := by
        have hz := congrArg ExtraspecialMinusTwo.z hg
        have h0 : (⟨0, Nat.succ_pos m⟩ : Fin (m + 1)) = 0 := rfl
        simp only [sq_eq, one_z, minusTwoCocycle_def, Nat.succ_pos m, ↓reduceDIte, h0,
          symplecticCocycle_def, Fin.sum_univ_succ] at hz
        have h0_one : (g.vec 0).1 * (g.vec 0).2 +
            ((g.vec 0).1 * (g.vec 0).1 + (g.vec 0).2 * (g.vec 0).2) = 1 := by
          rcases zmod_two_eq_zero_or_one (g.vec 0).1 with a | a <;>
            rcases zmod_two_eq_zero_or_one (g.vec 0).2 with b | b
          · exact absurd (Prod.ext a b) hg0
          · simp only [a, b]; decide
          · simp only [a, b]; decide
          · simp only [a, b]; decide
        have hadd : ∀ u s v : ZMod 2, u + s + v = 0 → u + v = 1 → s = 1 := by decide
        rw [symplecticCocycle_def]
        exact hadd _ _ _ hz h0_one
      have hex : ∃ k : Fin m, g.vec k.succ = (1, 1) := by
        by_contra hall; push Not at hall
        have hsum : symplecticCocycle 2 m (Fin.tail g.vec) (Fin.tail g.vec) = 0 := by
          rw [symplecticCocycle_def, Finset.sum_eq_zero]; intro k _
          rcases zmod_two_eq_zero_or_one (g.vec k.succ).1 with a | a <;>
            rcases zmod_two_eq_zero_or_one (g.vec k.succ).2 with b | b
          · simp [Fin.tail, a]
          · simp [Fin.tail, a]
          · simp [Fin.tail, b]
          · exact absurd (Prod.ext a b) (hall k)
        exact absurd (hsum ▸ htail_coc) (by decide)
      obtain ⟨k, hk11⟩ := hex
      let mk := mixedInv (g.vec 0) k
      have hmk_sq : mk ^ 2 = 1 := mixedInv_sq hg0 k
      have hc_mkg : Commute mk g := by
        rw [commute_iff, stdSympBilin_apply, Fin.sum_univ_succ]
        simp only [mk, mixedInv_vec, Fin.cons_zero, Fin.cons_succ, sub_self, zero_add]
        rw [Finset.sum_eq_zero]; intro j _
        by_cases hjk : j = k
        · subst hjk; simp [hk11]
        · simp [hsne hjk]
      let g' := mk * g
      have hg'_sq : g' ^ 2 = 1 := (hc_mkg.mul_pow 2).trans (by rw [hmk_sq, hg, one_mul])
      have hg'_0 : g'.vec 0 = 0 := by
        simp only [g', mul_vec, mk, mixedInv_vec, Pi.add_apply, Fin.cons_zero]
        exact Prod.ext (CharTwo.add_self_eq_zero _) (CharTwo.add_self_eq_zero _)
      have hmk_H : CommutingTorsionPi1.of (d := 2) mk hmk_sq ∈ H := by
        rcases zmod_two_eq_zero_or_one (g.vec 0).1 with a | a <;>
          rcases zmod_two_eq_zero_or_one (g.vec 0).2 with b | b
        · exact absurd (Prod.ext a b) hg0
        · have hv : g.vec 0 = (0, 1) := Prod.ext a b
          have heq : mk = mixedInv (0, 1) k := congrArg (fun u ↦ mixedInv u k) hv
          have hGy_H : Gy k ∈ H := by
            rw [hGy_eq k]; exact mul_mem hY0_H (mul_mem (hXp_H k) (hYp_H k))
          convert hGy_H using 1; dsimp [Gy]; congr 1
        · have hv : g.vec 0 = (1, 0) := Prod.ext a b
          have heq : mk = mixedInv (1, 0) k := congrArg (fun u ↦ mixedInv u k) hv
          have hGx_H : Gx k ∈ H := by
            rw [hGx_eq k]; exact mul_mem hX0_H (mul_mem (hXp_H k) (hYp_H k))
          convert hGx_H using 1; dsimp [Gx]; congr 1
        · have hv : g.vec 0 = (1, 1) := Prod.ext a b
          have heq : mk = mixedInv (1, 1) k := congrArg (fun u ↦ mixedInv u k) hv
          convert hcomm_X₀Y₀.2 k using 1; congr 1
      have hof_eq : CommutingTorsionPi1.of g hg =
          CommutingTorsionPi1.of mk hmk_sq * CommutingTorsionPi1.of g' hg'_sq := by
        rw [CommutingTorsionPi1.of_mul_of_commute hmk_sq hg'_sq
          (by dsimp [g']; exact (Commute.refl _).mul_right hc_mkg)]
        congr 1; dsimp [g']; rw [← mul_assoc, ← sq, hmk_sq, one_mul]
      rw [hof_eq]; exact mul_mem hmk_H (hvec0 g' hg'_sq hg'_0)
  have hZX : ∀ i, Commute Z (X i) := Fin.cases hZX₀ hZXp
  have hZY : ∀ i, Commute Z (Y i) := Fin.cases hZY₀ hZYp
  have hXX : ∀ {i j}, i ≠ j → Commute (X i) (X j) := fun {i j} hij ↦ by
    revert hij
    refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
    · intro hij; exact absurd rfl hij
    · intro _; exact hX₀Xp b
    · intro _; exact (hX₀Xp a).symm
    · intro _; exact hXXp a b
  have hYY : ∀ {i j}, i ≠ j → Commute (Y i) (Y j) := fun {i j} hij ↦ by
    revert hij
    refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
    · intro hij; exact absurd rfl hij
    · intro _; exact hY₀Yp b
    · intro _; exact (hY₀Yp a).symm
    · intro _; exact hYYp a b
  have hXY : ∀ {i j}, i ≠ j → Commute (X i) (Y j) := fun {i j} hij ↦ by
    revert hij
    refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
    · intro hij; exact absurd rfl hij
    · intro _; exact hX₀Yp b
    · intro _; exact (hY₀Xp a).symm
    · intro hij; exact hXYp_ne fun h ↦ hij (congrArg Fin.succ h)
  have hXp_pow : ∀ i, ∃ a₁ a₂ : ℕ, X i ^ 2 = Z ^ a₁ * (1 : _) ^ a₂ :=
    Fin.cases ⟨1, 0, by change X₀ ^ 2 = _; rw [hX₀_sq, pow_one, pow_zero, mul_one]⟩
      fun k ↦ ⟨0, 0, by simp [X, hXp2 k]⟩
  have hYp_pow : ∀ i, ∃ a₁ a₂ : ℕ, Y i ^ 2 = Z ^ a₁ * (1 : _) ^ a₂ :=
    Fin.cases ⟨1, 0, by change Y₀ ^ 2 = _; rw [hY₀_sq, pow_one, pow_zero, mul_one]⟩
      fun k ↦ ⟨0, 0, by simp [Y, hYp2 k]⟩
  have hcomm_XY : ∀ i, ∃ a₁ a₂ : ℕ, ⁅X i, Y i⁆⁻¹ = Z ^ a₁ * (1 : _) ^ a₂ := fun i ↦ by
    have hc : ⁅X i, Y i⁆ = Z := Fin.cases hcomm_X₀Y₀.1 hcomm_XYp i
    refine ⟨1, 0, ?_⟩; rw [hc, pow_one, pow_zero, mul_one]
    exact inv_eq_of_mul_eq_one_right (by rwa [← sq])
  have hnf := surjective_normalFormEval (m₁ := 2) (m₂ := 1) (p := 2) (n := m + 1)
    (by decide) (by decide) (by decide) Z 1 X Y hZ2 (one_pow 1) (Commute.one_right Z)
    hZX hZY (fun _ ↦ Commute.one_left _) (fun _ ↦ Commute.one_left _)
    hXX hYY hXY hXp_pow hYp_pow hcomm_XY
    (CommutingTorsionPi1.eq_top_of_forall_of_mem hgen_mem)
  have hsurj : Function.Surjective
      (CommutingTorsionPi1.toGroup 2 (ExtraspecialMinusTwo (m + 1))) := by
    intro g
    let φ := CommutingTorsionPi1.toGroup 2 (ExtraspecialMinusTwo (m + 1))
    have hX_vec : ∀ i, (φ (X i)).vec = Pi.single i (1, 0) := Fin.cases
      (by
        change (φ (Gx k₀ * (Xp k₀ * Yp k₀)⁻¹)).vec = _
        dsimp [φ, Gx, Xp, Yp, ι, emb]
        rw [map_mul, map_inv, map_mul]
        simp only [CommutingTorsionPi1.map_of, CommutingTorsionPi1.toGroup_of,
          shiftSucc_xGen, shiftSucc_yGen]
        funext r; refine Fin.cases (by simp) (fun j ↦ ?_) r
        simp only [mul_vec, inv_vec, mixedInv_vec, xGen_vec, yGen_vec, Pi.add_apply, Fin.cons_succ]
        by_cases hjk : j = k₀
        · subst hjk; simp only [Pi.single_eq_same, hsne (Fin.succ_ne_zero k₀)]; decide
        · have hsj : j.succ ≠ k₀.succ := fun h ↦ hjk (Fin.succ_injective m h)
          simp [hsne hjk, hsne hsj])
      (fun k ↦ by simp [φ, X, Xp, ι, emb])
    have hY_vec : ∀ i, (φ (Y i)).vec = Pi.single i (0, 1) := Fin.cases
      (by
        change (φ (Gy k₀ * (Xp k₀ * Yp k₀)⁻¹)).vec = _
        dsimp [φ, Gy, Xp, Yp, ι, emb]
        rw [map_mul, map_inv, map_mul]
        simp only [CommutingTorsionPi1.map_of, CommutingTorsionPi1.toGroup_of,
          shiftSucc_xGen, shiftSucc_yGen]
        funext r; refine Fin.cases (by simp) (fun j ↦ ?_) r
        simp only [mul_vec, inv_vec, mixedInv_vec, xGen_vec, yGen_vec, Pi.add_apply, Fin.cons_succ]
        by_cases hjk : j = k₀
        · subst hjk; simp only [Pi.single_eq_same, hsne (Fin.succ_ne_zero k₀)]; decide
        · have hsj : j.succ ≠ k₀.succ := fun h ↦ hjk (Fin.succ_injective m h)
          simp [hsne hjk, hsne hsj])
      (fun k ↦ by simp [φ, Y, Yp, ι, emb])
    obtain ⟨xv, hxv⟩ := exists_planeGen_vec_two φ ExtraspecialMinusTwo.vec rfl
      (fun _ _ ↦ rfl) X Y hX_vec hY_vec g.vec
    have hφZ : φ Z = centralGen (m + 1) := by simp [φ, Z, ι, emb]
    rcases zmod_two_eq_zero_or_one (g.z - (φ xv).z) with hdz | hdz
    · exact ⟨xv, ExtraspecialMinusTwo.ext hxv (sub_eq_zero.mp hdz).symm⟩
    · refine ⟨Z * xv, ?_⟩
      rw [map_mul, hφZ]
      refine ExtraspecialMinusTwo.ext
        (by simp only [mul_vec, centralGen_vec, zero_add]; exact hxv) ?_
      change 1 + (φ xv).z + minusTwoCocycle (m + 1) (centralGen (m + 1)).vec _ = g.z
      rw [centralGen_vec, minusTwoCocycle_zero_left, add_zero]; linear_combination -hdz
  have hcard : 2 * 1 * 2 ^ (2 * (m + 1)) ≤ Fintype.card (ExtraspecialMinusTwo (m + 1)) := by
    have hc := natCard_eq (n := m + 1)
    rw [Nat.card_eq_fintype_card] at hc; rw [hc, pow_succ', mul_one]
  exact mulEquivOfSurjectiveAndNormalForm _ hsurj _ hnf hcard

/-- Simplicial bridge for `ExtraspecialMinusTwo n` ($n \ge 3$). -/
noncomputable def commutativeFundamentalGroupTwoMulEquiv {n : ℕ} (hn : 3 ≤ n) :
    SSet.commutativeFundamentalGroup 2 (ExtraspecialMinusTwo n) ≃* ExtraspecialMinusTwo n :=
  (CommutingTorsionPi1.mulEquivCommutativeFundamentalGroup 2 _).symm.trans
    (commutingTorsionPi1TwoMulEquiv hn)

/-- For all $n \ge 3$, `CommutingTorsionPi1 2 (ExtraspecialMinusTwo n)` is NOT isomorphic to
`twistedDiagSubgroup (ExtraspecialMinusTwo n)` ($2^{2n+1} \neq 2^{2n+2}$). -/
theorem not_nonempty_commutingTorsionPi1Two_mulEquiv_twistedDiag {n : ℕ} (hn : 3 ≤ n) :
    ¬ Nonempty (CommutingTorsionPi1 2 (ExtraspecialMinusTwo n) ≃*
      twistedDiagSubgroup (ExtraspecialMinusTwo n)) := by
  rintro ⟨e⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hE := isExtraspecialPGroup_iff.mp (isExtraspecialPGroup (n := n) (by omega))
  have h1 : Nat.card (ExtraspecialMinusTwo n) =
      Nat.card (twistedDiagSubgroup (ExtraspecialMinusTwo n)) :=
    Nat.card_congr ((commutingTorsionPi1TwoMulEquiv hn).symm.trans e).toEquiv
  rw [natCard_twistedDiagSubgroup, natCard_eq, hE.2.2.1, hE.2.2.2] at h1
  have hpos : 0 < 2 ^ (2 * n + 1) := Nat.pos_of_ne_zero (by positivity)
  omega

private lemma minus_two_comm_inv_cases (u₀ u₁ v₀ v₁ : ZMod 2 × ZMod 2) :
    u₀.1 * u₀.2 + u₁.1 * u₁.2 + (u₀.1 * u₀.1 + u₀.2 * u₀.2) = 0 →
    v₀.1 * v₀.2 + v₁.1 * v₁.2 + (v₀.1 * v₀.1 + v₀.2 * v₀.2) = 0 →
    (u₀.1 * v₀.2 - v₀.1 * u₀.2) + (u₁.1 * v₁.2 - v₁.1 * u₁.2) = 0 →
    (u₀ = 0 ∧ u₁ = 0) ∨ (v₀ = 0 ∧ v₁ = 0) ∨ (u₀ = v₀ ∧ u₁ = v₁) := by
  rcases u₀ with ⟨a, b⟩; rcases u₁ with ⟨c, d⟩; rcases v₀ with ⟨e, f⟩; rcases v₁ with ⟨g, h⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    fin_cases e <;> fin_cases f <;> fin_cases g <;> fin_cases h <;> decide

/-- At $n = 2$, `CommutingTorsionPi1 2 (ExtraspecialMinusTwo 2)` ($Q_8 \circ D_8$) is infinite
(sharpness of $n \ge 3$ in `commutingTorsionPi1TwoMulEquiv`). -/
theorem infinite_commutingTorsionPi1Two_two :
    Infinite (CommutingTorsionPi1 2 (ExtraspecialMinusTwo 2)) := by
  let s₀ : Equiv.Perm ℤ :=
    { toFun := fun x ↦ -x, invFun := fun x ↦ -x,
      left_inv := neg_neg, right_inv := neg_neg }
  let s₁ : Equiv.Perm ℤ :=
    { toFun := fun x ↦ 1 - x, invFun := fun x ↦ 1 - x,
      left_inv := fun x ↦ by ring, right_inv := fun x ↦ by ring }
  have hs₀_sq : s₀ * s₀ = 1 := by ext x; exact neg_neg x
  have hs₁_sq : s₁ * s₁ = 1 := by ext x; change 1 - (1 - x) = x; ring
  let f0 : (ZMod 2 × ZMod 2) → (ZMod 2 × ZMod 2) → Equiv.Perm ℤ := fun u₀ u₁ ↦
    if u₀ = 0 ∧ u₁ = (1, 0) then s₀ else if u₀ = 0 ∧ u₁ = (0, 1) then s₁ else 1
  have hf0_zero : f0 0 0 = 1 := by
    simp [f0, show (0 : ZMod 2 × ZMod 2) ≠ (1, 0) by decide,
      show (0 : ZMod 2 × ZMod 2) ≠ (0, 1) by decide]
  let f : ∀ g : ExtraspecialMinusTwo 2, g ^ 2 = 1 → Equiv.Perm ℤ :=
    fun g _ ↦ f0 (g.vec 0) (g.vec 1)
  let ψ : CommutingTorsionPi1 2 (ExtraspecialMinusTwo 2) →* Equiv.Perm ℤ :=
    CommutingTorsionPi1.lift f hf0_zero fun g h hg hh hc ↦ by
      have hQg : (g.vec 0).1 * (g.vec 0).2 + (g.vec 1).1 * (g.vec 1).2 +
          ((g.vec 0).1 * (g.vec 0).1 + (g.vec 0).2 * (g.vec 0).2) = 0 := by
        have hz := congrArg ExtraspecialMinusTwo.z hg
        simpa [sq_eq, minusTwoCocycle_def, symplecticCocycle_def, Fin.sum_univ_two] using hz
      have hQh : (h.vec 0).1 * (h.vec 0).2 + (h.vec 1).1 * (h.vec 1).2 +
          ((h.vec 0).1 * (h.vec 0).1 + (h.vec 0).2 * (h.vec 0).2) = 0 := by
        have hz := congrArg ExtraspecialMinusTwo.z hh
        simpa [sq_eq, minusTwoCocycle_def, symplecticCocycle_def, Fin.sum_univ_two] using hz
      have hB : ((g.vec 0).1 * (h.vec 0).2 - (h.vec 0).1 * (g.vec 0).2) +
          ((g.vec 1).1 * (h.vec 1).2 - (h.vec 1).1 * (g.vec 1).2) = 0 := by
        have hb0 := (commute_iff g h).mp hc
        rw [stdSympBilin_apply, Fin.sum_univ_two] at hb0; exact hb0
      change f0 (g.vec 0) (g.vec 1) * f0 (h.vec 0) (h.vec 1) =
        f0 (g.vec 0 + h.vec 0) (g.vec 1 + h.vec 1)
      rcases minus_two_comm_inv_cases (g.vec 0) (g.vec 1) (h.vec 0) (h.vec 1) hQg hQh hB with
        ⟨hg0, hg1⟩ | ⟨hh0, hh1⟩ | ⟨h0, h1⟩
      · rw [hg0, hg1, zero_add, zero_add, hf0_zero, one_mul]
      · rw [hh0, hh1, add_zero, add_zero, hf0_zero, mul_one]
      · have hz0 : g.vec 0 + h.vec 0 = 0 := by
          rw [h0]; exact Prod.ext (CharTwo.add_self_eq_zero _) (CharTwo.add_self_eq_zero _)
        have hz1 : g.vec 1 + h.vec 1 = 0 := by
          rw [h1]; exact Prod.ext (CharTwo.add_self_eq_zero _) (CharTwo.add_self_eq_zero _)
        rw [hz0, hz1, hf0_zero, ← h0, ← h1]
        dsimp [f0]
        by_cases c1 : g.vec 0 = 0 ∧ g.vec 1 = (1, 0)
        · simp [c1, hs₀_sq]
        · by_cases c2 : g.vec 0 = 0 ∧ g.vec 1 = (0, 1)
          · simp [c2, hs₁_sq]
          · simp [c1, c2]
  have hx1_eq : (xGen (1 : Fin 2) : ExtraspecialMinusTwo 2) =
      shiftSucc 1 (ExtraspecialPlus.xGen 2 0) := (shiftSucc_xGen 0).symm
  have hy1_eq : (yGen (1 : Fin 2) : ExtraspecialMinusTwo 2) =
      shiftSucc 1 (ExtraspecialPlus.yGen 2 0) := (shiftSucc_yGen 0).symm
  have hx1 : (xGen (1 : Fin 2) : ExtraspecialMinusTwo 2) ^ 2 = 1 := by
    rw [hx1_eq, ← map_pow, ExtraspecialPlus.xGen_sq_two, map_one]
  have hy1 : (yGen (1 : Fin 2) : ExtraspecialMinusTwo 2) ^ 2 = 1 := by
    rw [hy1_eq, ← map_pow, ExtraspecialPlus.yGen_sq_two, map_one]
  let γ := CommutingTorsionPi1.of (d := 2) (yGen (1 : Fin 2)) hy1 *
    CommutingTorsionPi1.of (xGen (1 : Fin 2)) hx1
  have hψγ : ψ γ = s₁ * s₀ := by
    rw [map_mul, CommutingTorsionPi1.lift_of, CommutingTorsionPi1.lift_of]
    have hf1 : f (yGen 1) hy1 = s₁ := by
      simp [f, f0, yGen_vec]
    have hf0 : f (xGen 1) hx1 = s₀ := by
      simp [f, f0, xGen_vec]
    rw [hf1, hf0]
  have hiter : ∀ k : ℕ, ((ψ γ) ^ k) 0 = (k : ℤ) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hψγ]
      change 1 - (- (k : ℤ)) = ((k + 1 : ℕ) : ℤ); push_cast; ring
  exact Infinite.of_injective (fun k : ℕ ↦ γ ^ k) fun a b hab ↦ by
    have := congrArg (fun x ↦ (ψ x) 0) hab; simp only [map_pow, hiter] at this; omega

/-- At $n = 2$, `CommutingTorsionPi1 2 (ExtraspecialMinusTwo 2)` is NOT isomorphic to the finite
group `twistedDiagSubgroup (ExtraspecialMinusTwo 2)`. -/
theorem not_nonempty_commutingTorsionPi1Two_mulEquiv_twistedDiag_two :
    ¬ Nonempty (CommutingTorsionPi1 2 (ExtraspecialMinusTwo 2) ≃*
      twistedDiagSubgroup (ExtraspecialMinusTwo 2)) := by
  rintro ⟨e⟩
  have := infinite_commutingTorsionPi1Two_two
  have := Finite.of_equiv _ e.symm.toEquiv
  exact not_finite (CommutingTorsionPi1 2 (ExtraspecialMinusTwo 2))

end ExtraspecialMinusTwo

end
