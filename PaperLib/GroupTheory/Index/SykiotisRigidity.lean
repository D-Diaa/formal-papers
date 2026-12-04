module

public import PaperLib.GroupTheory.Index.HyperbolicEnds

import PaperLib.GroupTheory.Cohomology.EndsL2Positivity

/-!
# Sykiotis's Finite-Index Rigidity Theorem, Virtually Free Multi-Ended Rigidity, and Sharpness

This module proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
1. **Upward finite-index inheritance and virtually free multi-ended rigidity**:
   - `Group.IsFiniteIndexRigid.of_finiteIndex`: if $F \le G$ has finite index and $F$ is
     finite-index rigid, then $G$ is finite-index rigid;
   - `Group.isFiniteIndexRigid_of_isVirtuallyFree_of_three_le_pairEndCount`: every virtually free
     group $G$ with $3 \le e(G, \{1\})$ is finite-index rigid (combining finite-index end
     invariance with Schreier's rank formula `FreeGroup.isFiniteIndexRigid_fin_iff`);
   - `FreeGroup.sykiotis_baseCase_fin`: for every $d \ge 2$, `FreeGroup (Fin d)` jointly satisfies
     `Group.IsFinitelyPresented`, `3 ≤ Group.pairEndCount (FreeGroup (Fin d)) ⊥`,
     `Group.IsNonElementaryWordHyperbolic`, `¬ Group.IsOneEnded`, and `Group.IsFiniteIndexRigid`;
   - `Group.sykiotis_sharpness_two_ends_int`, `Group.sykiotis_sharpness_one_ended_int_prod`, and
     `Group.sykiotis_sharpness_not_finitelyPresented_pi_int`: hypothesis-sharpness counterexamples
     showing that `3 ≤ Group.pairEndCount G ⊥` cannot be relaxed to $2$ ends (`Multiplicative ℤ`)
     or $1$ end (`Multiplicative (ℤ × ℤ)`), and that finite presentability cannot be dropped
     (`ℕ → Multiplicative ℤ`).
2. **Sykiotis's Finite-Index Rigidity Theorem and hyperbolic reduction**:
   - `Group.isFiniteIndexRigid_of_three_le_pairEndCount`: every finitely presented group `G` in
     universe `u` with at least `3` ends (`3 ≤ Group.pairEndCount G ⊥`) is finite-index rigid,
     proved via positivity and finite-index multiplicativity of the first $L^2$-Betti number
     (`PaperLib.GroupTheory.Cohomology.firstL2Betti_pos_of_three_le_pairEndCount` and
     `PaperLib.GroupTheory.Cohomology.isFiniteIndexRigid_of_firstL2Betti_pos`);
   - `Group.isFiniteIndexRigid_of_isNonElementaryWordHyperbolic_of_not_isOneEnded`: every
     multi-ended non-elementary word-hyperbolic group is finite-index rigid;
   - `Group.isFiniteIndexRigid_of_oneEnded_hyperbolic_case`: reduction of finite-index rigidity
     for all non-elementary word-hyperbolic groups to the one-ended case.

## Main results

- `Group.IsFiniteIndexRigid.of_finiteIndex`,
  `Group.isFiniteIndexRigid_of_isVirtuallyFree_of_three_le_pairEndCount`,
  `FreeGroup.sykiotis_baseCase_fin`, `Group.isFinitelyPresented_multiplicative_int_prod`,
  `Group.sykiotis_sharpness_two_ends_int`, `Group.sykiotis_sharpness_one_ended_int_prod`,
  `Group.sykiotis_sharpness_not_finitelyPresented_pi_int`.
- `Group.isFiniteIndexRigid_of_three_le_pairEndCount`,
  `Group.isFiniteIndexRigid_of_isNonElementaryWordHyperbolic_of_not_isOneEnded`,
  `Group.isFiniteIndexRigid_of_oneEnded_hyperbolic_case`.

## References

- M. Sykiotis, *Finite-index rigidity of finitely presented groups*, Israel J. Math. 226 (2018),
  395–408, Theorem 1.2.
- M. B. Bekka and A. Valette, *Group cohomology, harmonic functions and the first $L^2$-Betti
  number*, Potential Anal. 6 (1997), 313–326.
- W. Lück, *$L^2$-Invariants: Theory and Applications to Geometry and $K$-Theory*,
  Springer-Verlag, Berlin, 2002.
-/

public section

open scoped ENNReal

/-! ### 1. Upward Inheritance, Virtually Free Multi-Ended Case, and Sharpness -/

section FoundationsAndSharpness

namespace Group

private lemma index_comap_mulEquiv {H₁ H₂ : Type*} [Group H₁] [Group H₂] (φ : H₁ ≃* H₂)
    (M : Subgroup H₂) : (M.comap φ.toMonoidHom).index = M.index := by
  refine Nat.card_congr (Quotient.congr φ.toEquiv fun a b ↦ ?_)
  simp [QuotientGroup.leftRel_apply]

/-- **Upward finite-index inheritance of finite-index rigidity**: if a group `G` contains a
finite-index subgroup `F ≤ G` that is finite-index rigid (`Group.IsFiniteIndexRigid F`), then `G`
itself is finite-index rigid (`Group.IsFiniteIndexRigid G`). -/
theorem IsFiniteIndexRigid.of_finiteIndex {G : Type*} [Group G] (F : Subgroup G) [F.FiniteIndex]
    (hF : IsFiniteIndexRigid F) : IsFiniteIndexRigid G := by
  rw [isFiniteIndexRigid_iff] at hF ⊢
  intro H₁ H₂ hH₁ hH₂ ⟨φ⟩
  let _ : H₁.FiniteIndex := hH₁
  let _ : H₂.FiniteIndex := hH₂
  let K₁ : Subgroup H₁ := F.subgroupOf H₁
  have hK₁_fi : K₁.FiniteIndex := inferInstance
  let L₂ : Subgroup H₂ := K₁.map φ.toMonoidHom
  have hK₁_eq : L₂.comap φ.toMonoidHom = K₁ :=
    Subgroup.comap_map_eq_self_of_injective φ.injective K₁
  have hL₂_fi : L₂.FiniteIndex := ⟨by
    rw [← index_comap_mulEquiv φ L₂, hK₁_eq]
    exact hK₁_fi.index_ne_zero⟩
  let M₂ : Subgroup H₂ := L₂ ⊓ F.subgroupOf H₂
  have hM₂_fi : M₂.FiniteIndex := inferInstance
  let M₁ : Subgroup H₁ := M₂.comap φ.toMonoidHom
  have hM₁_idx_eq : M₁.index = M₂.index := index_comap_mulEquiv φ M₂
  have hM₁_fi : M₁.FiniteIndex := ⟨hM₁_idx_eq ▸ hM₂_fi.index_ne_zero⟩
  have hM₁_map : M₁.map φ.toMonoidHom = M₂ :=
    Subgroup.map_comap_eq_self_of_surjective φ.surjective M₂
  let ψ : M₁ ≃* M₂ := (φ.subgroupMap M₁).trans (MulEquiv.subgroupCongr hM₁_map)
  have hM₁_le_F : M₁.map H₁.subtype ≤ F := by
    rintro _ ⟨x, hx, rfl⟩
    have hxL₂ : φ x ∈ L₂ := (le_inf_iff.mp (le_refl M₂)).1 hx
    have hxK₁ : x ∈ K₁ := hK₁_eq ▸ hxL₂
    exact hxK₁
  have hM₂_le_F : M₂.map H₂.subtype ≤ F := by
    rintro _ ⟨y, hy, rfl⟩
    exact (le_inf_iff.mp (le_refl M₂)).2 hy
  let M₁' : Subgroup G := M₁.map H₁.subtype
  let M₂' : Subgroup G := M₂.map H₂.subtype
  let N₁ : Subgroup F := M₁'.subgroupOf F
  let N₂ : Subgroup F := M₂'.subgroupOf F
  have hM₁'_sub : M₁'.subgroupOf H₁ = M₁ :=
    Subgroup.comap_map_eq_self_of_injective H₁.subtype_injective M₁
  have hM₂'_sub : M₂'.subgroupOf H₂ = M₂ :=
    Subgroup.comap_map_eq_self_of_injective H₂.subtype_injective M₂
  have hM₁'_idx_H₁ : M₁'.index = M₁.index * H₁.index := by
    rw [← Subgroup.relIndex_mul_index (show M₁' ≤ H₁ from Subgroup.map_subtype_le M₁),
      Subgroup.relIndex, hM₁'_sub]
  have hM₂'_idx_H₂ : M₂'.index = M₂.index * H₂.index := by
    rw [← Subgroup.relIndex_mul_index (show M₂' ≤ H₂ from Subgroup.map_subtype_le M₂),
      Subgroup.relIndex, hM₂'_sub]
  have hM₁'_idx_F : M₁'.index = N₁.index * F.index := by
    rw [← Subgroup.relIndex_mul_index hM₁_le_F]; rfl
  have hM₂'_idx_F : M₂'.index = N₂.index * F.index := by
    rw [← Subgroup.relIndex_mul_index hM₂_le_F]; rfl
  have hN₁_fi : N₁.FiniteIndex := ⟨fun h0 ↦ by
    rw [h0, zero_mul] at hM₁'_idx_F
    exact (mul_ne_zero hM₁_fi.index_ne_zero hH₁.index_ne_zero) (hM₁'_idx_H₁ ▸ hM₁'_idx_F)⟩
  have hN₂_fi : N₂.FiniteIndex := ⟨fun h0 ↦ by
    rw [h0, zero_mul] at hM₂'_idx_F
    exact (mul_ne_zero hM₂_fi.index_ne_zero hH₂.index_ne_zero) (hM₂'_idx_H₂ ▸ hM₂'_idx_F)⟩
  let e₁ : M₁ ≃* N₁ :=
    (M₁.equivMapOfInjective H₁.subtype H₁.subtype_injective).trans
      (Subgroup.subgroupOfEquivOfLe hM₁_le_F).symm
  let e₂ : M₂ ≃* N₂ :=
    (M₂.equivMapOfInjective H₂.subtype H₂.subtype_injective).trans
      (Subgroup.subgroupOfEquivOfLe hM₂_le_F).symm
  have hN_idx : N₁.index = N₂.index := hF N₁ N₂ hN₁_fi hN₂_fi ⟨e₁.symm.trans (ψ.trans e₂)⟩
  have hprod : M₂.index * H₁.index = M₂.index * H₂.index := by
    calc M₂.index * H₁.index = M₁.index * H₁.index := by rw [hM₁_idx_eq]
      _ = M₁'.index := hM₁'_idx_H₁.symm
      _ = N₁.index * F.index := hM₁'_idx_F
      _ = N₂.index * F.index := by rw [hN_idx]
      _ = M₂'.index := hM₂'_idx_F.symm
      _ = M₂.index * H₂.index := hM₂'_idx_H₂
  exact Nat.mul_left_cancel (Nat.pos_of_ne_zero hM₂_fi.index_ne_zero) hprod

/-- **Finite-Index Rigidity of Multi-Ended Virtually Free Groups** (proved under standard Lean
axioms): every virtually free group `G` (`Group.IsVirtuallyFree G`) with at least `3` ends
(`3 ≤ Group.pairEndCount G ⊥`) is finite-index rigid (`Group.IsFiniteIndexRigid G`). -/
theorem isFiniteIndexRigid_of_isVirtuallyFree_of_three_le_pairEndCount {G : Type*} [Group G]
    [IsVirtuallyFree G] (hend : 3 ≤ pairEndCount G ⊥) : IsFiniteIndexRigid G := by
  have hfg : Group.FG G := by
    by_contra hnot
    rw [pairEndCount_eq_zero_of_not_fg ⊥ hnot] at hend
    exact absurd hend (by decide)
  let _ : Group.FG G := hfg
  obtain ⟨F, n, hF_fi, ⟨e⟩⟩ := (isVirtuallyFree_iff_exists_mulEquiv_freeGroupFin G).mp inferInstance
  let _ : F.FiniteIndex := hF_fi
  have hend_Fn : 3 ≤ pairEndCount (FreeGroup (Fin n)) ⊥ := by
    rwa [e.pairEndCount_bot_eq, pairEndCount_subgroup_bot_eq F]
  have hn_ne_one : n ≠ 1 := by
    rintro rfl
    have e₁ : FreeGroup (Fin 1) ≃* Multiplicative ℤ :=
      (FreeGroup.freeGroupCongr (Equiv.ofUnique (Fin 1) Unit)).trans
        FreeGroup.mulEquivIntOfUnique
    rw [e₁.pairEndCount_bot_eq, pairEndCount_int_bot] at hend_Fn
    exact absurd hend_Fn (by decide)
  have hrig_Fn : IsFiniteIndexRigid (FreeGroup (Fin n)) :=
    (FreeGroup.isFiniteIndexRigid_fin_iff n).mpr hn_ne_one
  exact IsFiniteIndexRigid.of_finiteIndex F (e.isFiniteIndexRigid_iff.mp hrig_Fn)

end Group

/-- **Joint Base-Case and Non-Vacuity Witness (`FreeGroup (Fin d)`, `d ≥ 2`)** (proved under
standard Lean axioms): for every `d ≥ 2`, `FreeGroup (Fin d)` is finitely presented, has at least
`3` ends, is non-elementary word-hyperbolic, is not one-ended, and is finite-index rigid. -/
theorem FreeGroup.sykiotis_baseCase_fin {d : ℕ} (hd : 2 ≤ d) :
    Group.IsFinitelyPresented (FreeGroup (Fin d)) ∧
      3 ≤ Group.pairEndCount (FreeGroup (Fin d)) ⊥ ∧
      Group.IsNonElementaryWordHyperbolic (FreeGroup (Fin d)) ∧
      ¬ Group.IsOneEnded (FreeGroup (Fin d)) ∧
      Group.IsFiniteIndexRigid (FreeGroup (Fin d)) :=
  ⟨inferInstance, FreeGroup.three_le_pairEndCount_fin hd,
    Group.isNonElementaryWordHyperbolic_freeGroup_fin hd,
    FreeGroup.not_isOneEnded_fin d,
    (FreeGroup.isFiniteIndexRigid_fin_iff d).mpr (by omega)⟩

namespace Group

/-- `Multiplicative (ℤ × ℤ)` is finitely presented (`Group.IsFinitelyPresented`). -/
instance isFinitelyPresented_multiplicative_int_prod :
    Group.IsFinitelyPresented (Multiplicative (ℤ × ℤ)) := by
  let gen : Fin 2 → Multiplicative (ℤ × ℤ) :=
    ![Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (0, 1)]
  let rel : FreeGroup (Fin 2) :=
    FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹
  let R : Set (FreeGroup (Fin 2)) := {rel}
  have hR1 : ∀ r ∈ R, FreeGroup.lift gen r = 1 := by
    intro r hr
    rw [Set.mem_singleton_iff.mp hr]
    exact Multiplicative.toAdd.injective (by simp [rel])
  let a : PresentedGroup R := PresentedGroup.of 0
  let b : PresentedGroup R := PresentedGroup.of 1
  have hab_comm : Commute a b := by
    rw [commute_iff_eq]
    have hrel_one : PresentedGroup.mk R rel = 1 :=
      PresentedGroup.mk_eq_one_iff.mpr (Subgroup.subset_normalClosure (Set.mem_singleton rel))
    have hmul : a * b * a⁻¹ * b⁻¹ = 1 := by simpa [rel, a, b, PresentedGroup.of] using hrel_one
    calc a * b = (a * b * a⁻¹ * b⁻¹) * b * a := by group
      _ = b * a := by rw [hmul, one_mul]
  have hspan : ∀ q : PresentedGroup R, ∃ m n : ℤ, q = a ^ m * b ^ n := by
    intro q
    obtain ⟨w, rfl⟩ := PresentedGroup.mk_surjective R q
    induction w using FreeGroup.induction_on with
    | one => exact ⟨0, 0, by simp⟩
    | of i =>
      fin_cases i
      · exact ⟨1, 0, by simp [a, PresentedGroup.of]⟩
      · exact ⟨0, 1, by simp [b, PresentedGroup.of]⟩
    | inv_of i _ =>
      fin_cases i
      · exact ⟨-1, 0, by simp [a, PresentedGroup.of]⟩
      · exact ⟨0, -1, by simp [b, PresentedGroup.of]⟩
    | mul u v ihu ihv =>
      obtain ⟨m₁, n₁, hu⟩ := ihu
      obtain ⟨m₂, n₂, hv⟩ := ihv
      refine ⟨m₁ + m₂, n₁ + n₂, ?_⟩
      rw [map_mul, hu, hv, zpow_add, zpow_add]
      have hcomm_zpow : b ^ n₁ * a ^ m₂ = a ^ m₂ * b ^ n₁ :=
        (hab_comm.symm.zpow_left n₁).zpow_right m₂
      calc a ^ m₁ * b ^ n₁ * (a ^ m₂ * b ^ n₂)
          = a ^ m₁ * (b ^ n₁ * a ^ m₂) * b ^ n₂ := by group
        _ = a ^ m₁ * (a ^ m₂ * b ^ n₁) * b ^ n₂ := by rw [hcomm_zpow]
        _ = a ^ m₁ * a ^ m₂ * (b ^ n₁ * b ^ n₂) := by group
  let ψ : PresentedGroup R →* Multiplicative (ℤ × ℤ) := PresentedGroup.toGroup hR1
  have hψ_a : ψ a = Multiplicative.ofAdd (1, 0) := PresentedGroup.toGroup.of hR1
  have hψ_b : ψ b = Multiplicative.ofAdd (0, 1) := PresentedGroup.toGroup.of hR1
  have hψ_eval : ∀ m n : ℤ, ψ (a ^ m * b ^ n) = Multiplicative.ofAdd (m, n) := fun m n ↦ by
    rw [map_mul, map_zpow, map_zpow, hψ_a, hψ_b, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add]
    congr 1; ext <;> simp
  have hbij : Function.Bijective ψ := by
    refine ⟨?_, fun z ↦ ⟨a ^ (Multiplicative.toAdd z).1 * b ^ (Multiplicative.toAdd z).2, ?_⟩⟩
    · rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
      intro q hq
      obtain ⟨m, n, rfl⟩ := hspan q
      have heval : Multiplicative.ofAdd (m, n) = Multiplicative.ofAdd ((0 : ℤ), (0 : ℤ)) :=
        (hψ_eval m n).symm.trans hq
      have hmn := Multiplicative.ofAdd.injective heval
      obtain rfl : m = 0 := congrArg Prod.fst hmn
      obtain rfl : n = 0 := congrArg Prod.snd hmn
      simp
    · rw [hψ_eval]; exact congrArg Multiplicative.ofAdd (Prod.eta _)
  have _ : Finite R := Set.finite_singleton rel
  exact Group.IsFinitelyPresented.equiv (MulEquiv.ofBijective ψ hbij)

/-- **Hypothesis-Sharpness Counterexample (`2` ends)**: `Multiplicative ℤ` is nontrivial,
finitely presented, and has `Group.pairEndCount (Multiplicative ℤ) ⊥ = 2` (showing `3 ≤ ...` cannot
be relaxed to `2`), yet fails `Group.IsFiniteIndexRigid`. -/
theorem sykiotis_sharpness_two_ends_int :
    Nontrivial (Multiplicative ℤ) ∧
      Group.IsFinitelyPresented (Multiplicative ℤ) ∧
      pairEndCount (Multiplicative ℤ) ⊥ = 2 ∧
      ¬ IsFiniteIndexRigid (Multiplicative ℤ) :=
  ⟨inferInstance, inferInstance, pairEndCount_int_bot, not_isFiniteIndexRigid_multiplicative_int⟩

/-- **Hypothesis-Sharpness Counterexample (`1` end, non-virtually-free)**:
`Multiplicative (ℤ × ℤ)` is nontrivial, finitely presented, not virtually free, and one-ended
(`pairEndCount = 1`), yet fails `Group.IsFiniteIndexRigid`. -/
theorem sykiotis_sharpness_one_ended_int_prod :
    Nontrivial (Multiplicative (ℤ × ℤ)) ∧
      Group.IsFinitelyPresented (Multiplicative (ℤ × ℤ)) ∧
      ¬ IsVirtuallyFree (Multiplicative (ℤ × ℤ)) ∧
      pairEndCount (Multiplicative (ℤ × ℤ)) ⊥ = 1 ∧
      ¬ IsFiniteIndexRigid (Multiplicative (ℤ × ℤ)) := by
  have hnontriv : Nontrivial (Multiplicative (ℤ × ℤ)) :=
    ⟨Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (1, 0),
      fun h ↦ by simpa using Multiplicative.ofAdd.injective h⟩
  refine ⟨hnontriv, inferInstance, not_isVirtuallyFree_multiplicative_prod_int,
    pairEndCount_intProd_bot, fun hrig ↦ ?_⟩
  rw [isFiniteIndexRigid_iff] at hrig
  let H : Subgroup (Multiplicative (ℤ × ℤ)) :=
    { carrier := { x | (2 : ℤ) ∣ (Multiplicative.toAdd x).1 }
      one_mem' := ⟨0, by simp⟩
      mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by simp [ha, hb]; ring⟩
      inv_mem' := fun ⟨a, ha⟩ ↦ ⟨-a, by simp [ha]⟩ }
  have hfin : H.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, Subgroup.index_eq_card]
    have : Finite (Multiplicative (ℤ × ℤ) ⧸ H) :=
      Finite.of_surjective (fun b : Bool ↦
          ((Multiplicative.ofAdd (if b then (0, 0) else (1, 0)) : Multiplicative (ℤ × ℤ)) :
            Multiplicative (ℤ × ℤ) ⧸ H))
        fun q ↦ let ⟨x, hx⟩ := QuotientGroup.mk_surjective q; hx ▸
          if h2 : (2 : ℤ) ∣ (Multiplicative.toAdd x).1 then
            ⟨true, QuotientGroup.eq.mpr (by simpa [H] using h2)⟩
          else ⟨false, QuotientGroup.eq.mpr (by
            change (2 : ℤ) ∣ (Multiplicative.toAdd
              ((Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))⁻¹ * x)).1
            rw [toAdd_mul, toAdd_inv, toAdd_ofAdd]; dsimp; omega)⟩
    exact Nat.card_pos.ne'
  let e : (⊤ : Subgroup (Multiplicative (ℤ × ℤ))) ≃* H :=
    { toFun := fun x ↦
        ⟨Multiplicative.ofAdd (2 * (Multiplicative.toAdd x.1).1, (Multiplicative.toAdd x.1).2),
          ⟨_, rfl⟩⟩
      invFun := fun y ↦
        ⟨Multiplicative.ofAdd ((Multiplicative.toAdd y.1).1 / 2, (Multiplicative.toAdd y.1).2),
          trivial⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Multiplicative.toAdd.injective (by ext <;> simp))
      right_inv := fun ⟨y, ⟨k, hk⟩⟩ ↦ Subtype.ext (Multiplicative.toAdd.injective (by
        ext <;> simp [hk]))
      map_mul' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Subtype.ext (Multiplicative.toAdd.injective (by
        ext <;> simp; ring)) }
  have hidx := hrig ⊤ H inferInstance hfin ⟨e⟩
  rw [Subgroup.index_top] at hidx
  have hmem : Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)) ∈ H :=
    (Subgroup.index_eq_one.mp hidx.symm).symm ▸ Subgroup.mem_top _
  rcases hmem with ⟨k, hk⟩
  simp only [toAdd_ofAdd] at hk
  omega

/-- **Hypothesis-Sharpness Counterexample (dropping `IsFinitelyPresented`)**: the uncountable
product `ℕ → Multiplicative ℤ` is nontrivial, not finitely presented, and not virtually free, and
fails `Group.IsFiniteIndexRigid`. -/
theorem sykiotis_sharpness_not_finitelyPresented_pi_int :
    Nontrivial (ℕ → Multiplicative ℤ) ∧
      ¬ Group.IsFinitelyPresented (ℕ → Multiplicative ℤ) ∧
      ¬ IsVirtuallyFree (ℕ → Multiplicative ℤ) ∧
      ¬ IsFiniteIndexRigid (ℕ → Multiplicative ℤ) := by
  classical
  have hnontriv : Nontrivial (ℕ → Multiplicative ℤ) :=
    ⟨1, fun _ ↦ Multiplicative.ofAdd 1, fun h ↦ by
      have h0 := congrArg Multiplicative.toAdd (congr_fun h 0)
      simp at h0⟩
  have hnotvf : ¬ IsVirtuallyFree (ℕ → Multiplicative ℤ) := fun hvf ↦ by
    let _ : IsVirtuallyFree (ℕ → Multiplicative ℤ) := hvf
    let ι : Multiplicative (ℤ × ℤ) →* (ℕ → Multiplicative ℤ) :=
      { toFun := fun z n ↦ match n with
          | 0 => Multiplicative.ofAdd (Multiplicative.toAdd z).1
          | 1 => Multiplicative.ofAdd (Multiplicative.toAdd z).2
          | _ + 2 => 1
        map_one' := by ext (_ | _ | _) <;> rfl
        map_mul' := fun x y ↦ by ext (_ | _ | _) <;> simp [← ofAdd_add] }
    have hinj : Function.Injective ι := fun x y hxy ↦ by
      have h0 := Multiplicative.ofAdd.injective (congr_fun hxy 0)
      have h1 := Multiplicative.ofAdd.injective (congr_fun hxy 1)
      exact Multiplicative.toAdd.injective (Prod.ext h0 h1)
    have hvf_range : IsVirtuallyFree ι.range := inferInstance
    exact not_isVirtuallyFree_multiplicative_prod_int
      ((MulEquiv.ofBijective ι.rangeRestrict ⟨fun a b h ↦ hinj (congrArg Subtype.val h),
        ι.rangeRestrict_surjective⟩).isVirtuallyFree_iff.mpr hvf_range)
  refine ⟨hnontriv, not_isFinitelyPresented_pi_int, hnotvf, fun hrig ↦ ?_⟩
  rw [isFiniteIndexRigid_iff] at hrig
  let H : Subgroup (ℕ → Multiplicative ℤ) :=
    { carrier := { f | (2 : ℤ) ∣ Multiplicative.toAdd (f 0) }
      one_mem' := ⟨0, by simp⟩
      mul_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ⟨a + b, by simp [ha, hb]; ring⟩
      inv_mem' := fun ⟨a, ha⟩ ↦ ⟨-a, by simp [ha]⟩ }
  let δ₀ : ℕ → Multiplicative ℤ := Function.update 1 0 (Multiplicative.ofAdd 1)
  have hfin : H.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, Subgroup.index_eq_card]
    have : Finite ((ℕ → Multiplicative ℤ) ⧸ H) :=
      Finite.of_surjective (fun b : Bool ↦
          ((if b then 1 else δ₀ : ℕ → Multiplicative ℤ) : (ℕ → Multiplicative ℤ) ⧸ H))
        fun q ↦ let ⟨f, hf⟩ := QuotientGroup.mk_surjective q; hf ▸
          if h2 : (2 : ℤ) ∣ Multiplicative.toAdd (f 0) then
            ⟨true, QuotientGroup.eq.mpr (by simpa [H] using h2)⟩
          else ⟨false, QuotientGroup.eq.mpr (by
            change (2 : ℤ) ∣ Multiplicative.toAdd ((δ₀⁻¹ * f) 0)
            simp only [Pi.mul_apply, Pi.inv_apply, δ₀, Function.update_self, toAdd_mul, toAdd_inv,
              toAdd_ofAdd]
            omega)⟩
    exact Nat.card_pos.ne'
  let e : (⊤ : Subgroup (ℕ → Multiplicative ℤ)) ≃* H :=
    { toFun := fun f ↦
        ⟨Function.update f.1 0 (Multiplicative.ofAdd (2 * Multiplicative.toAdd (f.1 0))),
          ⟨Multiplicative.toAdd (f.1 0), by simp⟩⟩
      invFun := fun g ↦
        ⟨Function.update g.1 0 (Multiplicative.ofAdd (Multiplicative.toAdd (g.1 0) / 2)), trivial⟩
      left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (funext fun n ↦ by
        by_cases hn : n = 0
        · subst hn; simp
        · simp [hn])
      right_inv := fun ⟨g, ⟨k, hk⟩⟩ ↦ Subtype.ext (funext fun n ↦ by
        by_cases hn : n = 0
        · subst hn; apply Multiplicative.toAdd.injective; simp [hk]
        · simp [hn])
      map_mul' := fun ⟨f₁, _⟩ ⟨f₂, _⟩ ↦ Subtype.ext (funext fun n ↦ by
        by_cases hn : n = 0
        · subst hn; apply Multiplicative.toAdd.injective; simp; ring
        · simp [hn]) }
  have hidx := hrig ⊤ H inferInstance hfin ⟨e⟩
  rw [Subgroup.index_top] at hidx
  have hmem : δ₀ ∈ H := (Subgroup.index_eq_one.mp hidx.symm).symm ▸ Subgroup.mem_top _
  rcases hmem with ⟨k, hk⟩
  simp only [δ₀, Function.update_self, toAdd_ofAdd] at hk
  omega

end Group

end FoundationsAndSharpness

/-! ### 2. Sykiotis's Finite-Index Rigidity Theorem and Hyperbolic Corollaries -/

section SykiotisTheoremAndCorollaries

namespace Group

/-- **Sykiotis's Finite-Index Rigidity Theorem** (Sykiotis 2018, *Israel J. Math.* 226, 395–408,
Theorem 1.2): every finitely presented group `G` in universe `u` with at least `3` ends
(`3 ≤ Group.pairEndCount G ⊥`) is finite-index rigid (`Group.IsFiniteIndexRigid G`). -/
theorem isFiniteIndexRigid_of_three_le_pairEndCount.{u} {G : Type u} [Group G]
    [hfp : Group.IsFinitelyPresented G] (hend : 3 ≤ Group.pairEndCount G ⊥) :
    Group.IsFiniteIndexRigid G := by
  obtain ⟨_, φ, hsurj, _⟩ := hfp.out
  have _ : Group.FG G := Group.fg_of_surjective hsurj
  exact PaperLib.GroupTheory.Cohomology.isFiniteIndexRigid_of_firstL2Betti_pos G
    (PaperLib.GroupTheory.Cohomology.firstL2Betti_pos_of_three_le_pairEndCount hend)

/-- **Multi-Ended Hyperbolic Finite-Index Rigidity**: every non-elementary word-hyperbolic group
`G` (`Group.IsNonElementaryWordHyperbolic G`) that is not one-ended (`¬ Group.IsOneEnded G`) is
finite-index rigid (`Group.IsFiniteIndexRigid G`). -/
theorem isFiniteIndexRigid_of_isNonElementaryWordHyperbolic_of_not_isOneEnded.{u} {G : Type u}
    [Group G] (hG : IsNonElementaryWordHyperbolic G) (hnot1 : ¬ IsOneEnded G) :
    IsFiniteIndexRigid G := by
  have _ : Group.IsFinitelyPresented G := hG.isFinitelyPresented
  exact isFiniteIndexRigid_of_three_le_pairEndCount
    (three_le_pairEndCount_of_isNonElementaryWordHyperbolic_of_not_isOneEnded hG hnot1)

/-- **Reduction of Hyperbolic Finite-Index Rigidity to the One-Ended Case**: given finite-index
rigidity for every one-ended non-elementary word-hyperbolic group in universe `u`, every
non-elementary word-hyperbolic group in universe `u` is finite-index rigid. -/
theorem isFiniteIndexRigid_of_oneEnded_hyperbolic_case.{u}
    (hone : ∀ (G : Type u) [Group G],
      IsNonElementaryWordHyperbolic G → IsOneEnded G → IsFiniteIndexRigid G)
    {G : Type u} [Group G] (hG : IsNonElementaryWordHyperbolic G) :
    IsFiniteIndexRigid G :=
  by_cases (fun h1 : IsOneEnded G ↦ hone G hG h1)
    (fun h1 ↦ isFiniteIndexRigid_of_isNonElementaryWordHyperbolic_of_not_isOneEnded hG h1)

end Group

end SykiotisTheoremAndCorollaries
