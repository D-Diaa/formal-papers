module

public import PaperLib.Algebra.Module.BaerInjective
public import PaperLib.RingTheory.KrullDimension.LeftKrull
public import PaperLib.RingTheory.OreLocalization.GoldieRing

/-!
# Gordon–Robson's Theorem: Semiprime Rings with Left Krull Dimension Are Left Goldie

This module proves Gordon–Robson's theorem (1973, *J. Algebra* 25, 519–521) that every semiprime
ring with left Gabriel–Rentschler / Gordon–Robson Krull dimension is a semiprime left Goldie ring,
together with its module-theoretic and order-theoretic ingredients:

1. **Finite Goldie dimension from Krull dimension**: every left module with Krull dimension (and in
   particular every ring with left Krull dimension) has finite Goldie dimension
   (`Module.hasFiniteGoldieDim_of_hasKrullDim`, `Ring.hasFiniteGoldieDim_of_hasLeftKrullDim`).
2. **ACC on closed submodules and left annihilator ideals**: in any left module of finite Goldie
   dimension, the essentially closed submodules (`Submodule.IsClosedSubmodule`, reused from
   `PaperLib.Algebra.Module.BaerInjective`) satisfy the ascending chain condition
   (`Module.HasFiniteGoldieDim.wellFoundedGT_isClosedSubmodule`). Over a left nonsingular ring,
   every left annihilator ideal is closed
   (`Ring.isClosedSubmodule_leftAnnihilator_of_isLeftNonsingular`,
   `Ring.isClosedSubmodule_of_isLeftAnnihilatorIdeal`), so finite left Goldie dimension plus left
   nonsingularity implies `HasLeftAnnihilatorACC` and hence `IsLeftGoldieRing`.
3. **Gordon–Robson's theorem**: applying `PaperLib.Order.exists_critical_of_hasDeviation` to the
   submodule lattice of the left singular ideal `Module.singularSubmodule R R` proves that every
   semiprime ring with left Krull dimension is left nonsingular
   (`IsSemiprimeRing.isLeftNonsingular_of_hasLeftKrullDim`) and therefore left Goldie
   (`IsSemiprimeRing.isLeftGoldieRing_of_hasLeftKrullDim`).
4. **Strict class-containment witnesses**: `ℤ` and the noncommutative ring
   `Matrix (Fin 2) (Fin 2) ℤ` are nontrivial semiprime rings with left Krull dimension, whereas
   `MvPolynomial ℕ K` (for any field `K`, e.g. `ℚ`) is a nontrivial semiprime left Goldie ring
   without left Krull dimension.

## Main declarations

* `Module.hasFiniteGoldieDim_of_hasKrullDim`, `Ring.hasFiniteGoldieDim_of_hasLeftKrullDim`:
  finite Goldie dimension for modules and rings with Krull dimension.
* `Module.HasFiniteGoldieDim.wellFoundedGT_isClosedSubmodule`: ascending chain condition on
  essentially closed submodules (`Submodule.IsClosedSubmodule`) of a module of finite Goldie
  dimension.
* `Ring.isClosedSubmodule_leftAnnihilator_of_isLeftNonsingular`,
  `Ring.isClosedSubmodule_of_isLeftAnnihilatorIdeal`,
  `Ring.hasLeftAnnihilatorACC_of_hasFiniteGoldieDim_of_isLeftNonsingular`,
  `Ring.isLeftGoldieRing_of_hasFiniteGoldieDim_of_isLeftNonsingular`: closedness of left
  annihilator ideals and Goldie criterion for left nonsingular rings of finite left Goldie
  dimension.
* `IsSemiprimeRing.isLeftNonsingular_of_hasLeftKrullDim`,
  `IsSemiprimeRing.isLeftGoldieRing_of_hasLeftKrullDim`: Gordon–Robson's theorem.
* `MvPolynomial.isSemiprimeRing_and_isLeftGoldieRing_nat`,
  `exists_isSemiprimeRing_isLeftGoldieRing_not_hasLeftKrullDim`,
  `exists_isSemiprimeRing_hasLeftKrullDim`, `exists_noncomm_isSemiprimeRing_hasLeftKrullDim`:
  strict class-containment and commutative/noncommutative non-vacuity witnesses.
-/

@[expose] public section

universe u v

/-! ### Finite Goldie Dimension and ACC on Closed Submodules -/

section FiniteGoldieDimAndClosed

variable {R : Type u} {M : Type v} [Ring R] [AddCommGroup M] [Module R M]

/-- Every left `R`-module with Krull dimension has finite Goldie dimension. -/
theorem Module.hasFiniteGoldieDim_of_hasKrullDim (hK : Module.HasKrullDim R M) :
    Module.HasFiniteGoldieDim R M :=
  Module.hasFiniteGoldieDim_iff.mpr
    (PaperLib.IsModularLattice.not_exists_iSupIndep_nat_of_hasDeviation
      (Module.hasKrullDim_iff.mp hK))

/-- In any left `R`-module of finite Goldie dimension, the essentially closed submodules
(`Submodule.IsClosedSubmodule`) satisfy the ascending chain condition (`WellFoundedGT`). -/
theorem Module.HasFiniteGoldieDim.wellFoundedGT_isClosedSubmodule
    (hdim : Module.HasFiniteGoldieDim R M) :
    WellFoundedGT {N : Submodule R M // N.IsClosedSubmodule} := by
  classical
  rw [wellFoundedGT_iff_monotone_chain_condition]
  intro f
  by_contra hnot
  push Not at hnot
  have hstep : ∀ n : ℕ, ∃ m : ℕ, n ≤ m ∧ f n < f m := by
    intro n
    obtain ⟨m, hnm, hne⟩ := hnot n
    exact ⟨m, hnm, lt_of_le_of_ne (f.monotone hnm) hne⟩
  choose next hnext_le hnext_lt using hstep
  let idx : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ next prev
  have hidx_mono : Monotone idx := monotone_nat_of_le_succ fun n ↦ hnext_le (idx n)
  let N : ℕ → Submodule R M := fun n ↦ (f (idx n)).1
  have hN_mono : Monotone N := fun _ _ h ↦ f.monotone (hidx_mono h)
  have hN_lt : ∀ n : ℕ, N n < N (n + 1) := fun n ↦ hnext_lt (idx n)
  have hcomp : ∀ n : ℕ, ∃ U : Submodule R M, U ≤ N (n + 1) ∧ U ≠ ⊥ ∧ N n ⊓ U = ⊥ := by
    intro n
    have hnot_ess : ¬ TauCeti.IsEssential ((N n).comap (N (n + 1)).subtype) := fun hess ↦
      (hN_lt n).ne (Submodule.isClosedSubmodule_iff.mp (f (idx n)).2 (N (n + 1)) (hN_lt n).le hess)
    rw [TauCeti.isEssential_iff] at hnot_ess
    push Not at hnot_ess
    obtain ⟨K, hK_inf, hK_ne⟩ := hnot_ess
    refine ⟨K.map (N (n + 1)).subtype, Submodule.map_subtype_le (N (n + 1)) K, ?_, ?_⟩
    · intro hmap_bot
      apply hK_ne
      rw [eq_bot_iff]
      intro y hyK
      have hy0 : (y : M) ∈ (⊥ : Submodule R M) := hmap_bot ▸ Submodule.mem_map_of_mem hyK
      exact (Submodule.mem_bot R).mpr (Subtype.ext ((Submodule.mem_bot R).mp hy0))
    · rw [eq_bot_iff]
      rintro x ⟨hxN, y, hyK, rfl⟩
      have hy_inf : y ∈ (N n).comap (N (n + 1)).subtype ⊓ K := ⟨hxN, hyK⟩
      rw [hK_inf, Submodule.mem_bot] at hy_inf
      exact (Submodule.mem_bot R).mpr (congrArg Subtype.val hy_inf)
  choose U hU_le hU_ne hU_disj using hcomp
  refine (Module.hasFiniteGoldieDim_iff_not_exists_inf_biSup_lt_eq_bot.mp hdim)
    ⟨U, hU_ne, fun n ↦ ?_⟩
  have hsup_le : (⨆ k < n, U k) ≤ N n :=
    iSup₂_le fun k hk ↦ (hU_le k).trans (hN_mono (Nat.succ_le_of_lt hk))
  exact le_bot_iff.mp ((inf_le_inf_left (U n) hsup_le).trans (by rw [inf_comm, hU_disj n]))

end FiniteGoldieDimAndClosed

/-! ### Left Annihilator Ideals and Nonsingular Goldie Criterion -/

section NonsingularAnnihilator

variable {R : Type u} [Ring R]

/-- Every ring with left Krull dimension has finite left Goldie dimension. -/
theorem Ring.hasFiniteGoldieDim_of_hasLeftKrullDim (hK : Ring.HasLeftKrullDim R) :
    Module.HasFiniteGoldieDim R R :=
  Module.hasFiniteGoldieDim_of_hasKrullDim (Ring.hasLeftKrullDim_iff.mp hK)

/-- Over a left nonsingular ring `R`, every left annihilator `Ring.leftAnnihilator S` is an
essentially closed left ideal (`Submodule.IsClosedSubmodule`). -/
theorem Ring.isClosedSubmodule_leftAnnihilator_of_isLeftNonsingular
    (hns : Ring.IsLeftNonsingular R) (S : Set R) :
    (Ring.leftAnnihilator S).IsClosedSubmodule := by
  rw [Submodule.isClosedSubmodule_iff]
  intro K hle hess
  refine le_antisymm hle fun x hxK ↦ Ring.mem_leftAnnihilator.mpr fun s hsS ↦ ?_
  have hns' := Module.isNonsingular_iff_forall_ne_zero.mp ((Ring.isLeftNonsingular_iff R).mp hns)
  let φ : R →ₗ[R] K := LinearMap.toSpanSingleton R K ⟨x, hxK⟩
  refine hns' (x * s) ((hess.comap φ).mono fun r hr ↦ ?_)
  rw [Submodule.mem_comap, Submodule.mem_comap] at hr
  have hrx : r * x ∈ Ring.leftAnnihilator S := by
    simpa only [φ, LinearMap.toSpanSingleton_apply, Submodule.coe_subtype, Submodule.coe_smul,
      smul_eq_mul] using hr
  rw [Ideal.mem_torsionOf_iff, smul_eq_mul, ← mul_assoc]
  exact Ring.mem_leftAnnihilator.mp hrx s hsS

/-- Over a left nonsingular ring `R`, every left annihilator ideal (`IsLeftAnnihilatorIdeal R I`)
is essentially closed (`Submodule.IsClosedSubmodule`). -/
theorem Ring.isClosedSubmodule_of_isLeftAnnihilatorIdeal (hns : Ring.IsLeftNonsingular R)
    {I : Submodule R R} (hI : IsLeftAnnihilatorIdeal R I) :
    I.IsClosedSubmodule := by
  obtain ⟨S, rfl⟩ := isLeftAnnihilatorIdeal_iff.mp hI
  exact Ring.isClosedSubmodule_leftAnnihilator_of_isLeftNonsingular hns S

/-- Every left nonsingular ring of finite left Goldie dimension satisfies the ascending chain
condition on left annihilator ideals (`HasLeftAnnihilatorACC`). -/
theorem Ring.hasLeftAnnihilatorACC_of_hasFiniteGoldieDim_of_isLeftNonsingular
    (hdim : Module.HasFiniteGoldieDim R R) (hns : Ring.IsLeftNonsingular R) :
    HasLeftAnnihilatorACC R := by
  rw [hasLeftAnnihilatorACC_iff]
  have : WellFoundedGT {I : Submodule R R // I.IsClosedSubmodule} :=
    hdim.wellFoundedGT_isClosedSubmodule
  let emb : {I : Submodule R R // IsLeftAnnihilatorIdeal R I} ↪o
      {I : Submodule R R // I.IsClosedSubmodule} :=
    OrderEmbedding.ofMapLEIff
      (fun I ↦ ⟨I.1, Ring.isClosedSubmodule_of_isLeftAnnihilatorIdeal hns I.2⟩)
      fun _ _ ↦ Iff.rfl
  exact emb.dual.wellFoundedLT

/-- Every left nonsingular ring of finite left Goldie dimension is a left Goldie ring. -/
theorem Ring.isLeftGoldieRing_of_hasFiniteGoldieDim_of_isLeftNonsingular
    (hdim : Module.HasFiniteGoldieDim R R) (hns : Ring.IsLeftNonsingular R) :
    IsLeftGoldieRing R :=
  (isLeftGoldieRing_iff R).mpr
    ⟨hdim, Ring.hasLeftAnnihilatorACC_of_hasFiniteGoldieDim_of_isLeftNonsingular hdim hns⟩

end NonsingularAnnihilator

/-! ### Gordon–Robson's Theorem (1973) -/

section GordonRobson

variable {R : Type u} [Ring R]

private lemma krullDim_quotient_submodule_eq_intervalDeviation {M : Type v} [AddCommGroup M]
    [Module R M] (C : Submodule R M) (D : Submodule R C) :
    Module.krullDim R (C ⧸ D) =
      PaperLib.Order.intervalDeviation (Submodule R M) (D.map C.subtype) C := by
  let e : Set.Icc D (⊤ : Submodule R C) ≃o Set.Icc (D.map C.subtype) C :=
    { toFun := fun L ↦
        ⟨L.1.map C.subtype, Submodule.map_mono L.2.1, Submodule.map_subtype_le C L.1⟩
      invFun := fun K ↦
        ⟨K.1.comap C.subtype, Submodule.map_le_iff_le_comap.mp K.2.1, le_top⟩
      left_inv := fun L ↦ Subtype.ext (Submodule.comap_map_eq_of_injective C.injective_subtype L.1)
      right_inv := fun K ↦ Subtype.ext (by
        dsimp only
        rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_of_le_right K.2.2])
      map_rel_iff' := fun {L₁ L₂} ↦
        Submodule.map_le_map_iff_of_injective C.injective_subtype L₁.1 L₂.1 }
  rw [Submodule.krullDim_quotient_eq_intervalDeviation_top,
    PaperLib.Order.intervalDeviation_eq_deviation_Icc, PaperLib.OrderIso.deviation_eq e,
    ← PaperLib.Order.intervalDeviation_eq_deviation_Icc]

/-- **Gordon–Robson nonsingularity theorem**: every semiprime ring with left Krull dimension is
left nonsingular (`Ring.IsLeftNonsingular`). -/
theorem IsSemiprimeRing.isLeftNonsingular_of_hasLeftKrullDim (hsp : IsSemiprimeRing R)
    (hK : Ring.HasLeftKrullDim R) : Ring.IsLeftNonsingular R := by
  rw [Ring.isLeftNonsingular_iff, Module.isNonsingular_iff]
  by_contra hZ_ne
  let Z : Submodule R R := Module.singularSubmodule R R
  obtain ⟨z₀, hz₀Z, hz₀_ne⟩ := (Submodule.ne_bot_iff Z).mp hZ_ne
  have : Nontrivial Z := ⟨⟨z₀, hz₀Z⟩, 0, Subtype.coe_ne_coe.mp hz₀_ne⟩
  have : Nontrivial (Submodule R Z) := ⟨⊥, ⊤, bot_ne_top⟩
  have hZ_dev : PaperLib.Order.HasDeviation (Submodule R Z) :=
    Module.hasKrullDim_iff.mp (Z.hasKrullDim (Ring.hasLeftKrullDim_iff.mp hK))
  obtain ⟨β, C₀, hC₀_pos, hC₀_dev, -, hC₀_crit⟩ :=
    PaperLib.Order.exists_critical_of_hasDeviation hZ_dev
  have hC₀_krull : Module.krullDim R C₀ =
      ((β : WithTop Ordinal.{u}) : WithBot (WithTop Ordinal.{u})) := by
    rw [C₀.krullDim_eq_intervalDeviation_bot, hC₀_dev]
  have hcrit_quot : ∀ D : Submodule R C₀, D ≠ ⊥ →
      Module.krullDim R (C₀ ⧸ D) <
        ((β : WithTop Ordinal.{u}) : WithBot (WithTop Ordinal.{u})) := by
    intro D hD_ne
    rw [krullDim_quotient_submodule_eq_intervalDeviation]
    have hD_pos : ⊥ < D.map C₀.subtype := by
      rw [bot_lt_iff_ne_bot]
      intro hbot
      apply hD_ne
      rw [eq_bot_iff]
      intro y hyD
      have hy0 : (y : Z) ∈ (⊥ : Submodule R Z) := hbot ▸ Submodule.mem_map_of_mem hyD
      exact (Submodule.mem_bot R).mpr (Subtype.ext ((Submodule.mem_bot R).mp hy0))
    exact hC₀_crit (D.map C₀.subtype) hD_pos (Submodule.map_subtype_le C₀ D)
  obtain ⟨a, haC₀, ha_ne⟩ := (Submodule.ne_bot_iff C₀).mp hC₀_pos.ne'
  have ha1_ne : (a : R) ≠ 0 := fun h ↦ ha_ne (Subtype.ext h)
  have hara : ∃ r : R, (a : R) * r * (a : R) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact ha1_ne (hsp.eq_zero_of_forall_mul_self hall)
  obtain ⟨r, hara_ne⟩ := hara
  let c : Z := r • a
  have hcC₀ : c ∈ C₀ := C₀.smul_mem r haC₀
  let f : C₀ →ₗ[R] C₀ :=
    { toFun := fun y ↦ ⟨(y.1 : R) • c, C₀.smul_mem (y.1 : R) hcC₀⟩
      map_add' := fun y₁ y₂ ↦ Subtype.ext (add_smul (y₁.1 : R) (y₂.1 : R) c)
      map_smul' := fun s y ↦ Subtype.ext (mul_smul s (y.1 : R) c) }
  have hrange_ne : LinearMap.range f ≠ ⊥ := by
    rw [Submodule.ne_bot_iff]
    refine ⟨f ⟨a, haC₀⟩, ⟨⟨a, haC₀⟩, rfl⟩, fun h0 ↦ hara_ne ?_⟩
    have hval := congrArg (fun y : C₀ ↦ (y.1 : R)) h0
    simpa only [f, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul, smul_eq_mul,
      Submodule.coe_zero, c, mul_assoc] using hval
  have hker_ne : LinearMap.ker f ≠ ⊥ := by
    have hc_ess : TauCeti.IsEssential (Ideal.torsionOf R R (c : R)) :=
      Module.mem_singularSubmodule_iff.mp c.2
    obtain ⟨t, ht_ann, hta_ne⟩ :=
      TauCeti.isEssential_iff_forall_exists_smul.mp hc_ess (a : R) ha1_ne
    rw [Submodule.ne_bot_iff]
    refine ⟨t • ⟨a, haC₀⟩, ?_, fun h0 ↦ hta_ne ?_⟩
    · rw [LinearMap.mem_ker]
      apply Subtype.ext
      apply Subtype.ext
      rw [Ideal.mem_torsionOf_iff, smul_eq_mul] at ht_ann
      simpa only [f, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul, smul_eq_mul,
        Submodule.coe_zero] using ht_ann
    · have hval := congrArg (fun y : C₀ ↦ (y.1 : R)) h0
      simpa only [Submodule.coe_smul, smul_eq_mul, Submodule.coe_zero] using hval
  have hrange_lt : Module.krullDim R (LinearMap.range f) <
      ((β : WithTop Ordinal.{u}) : WithBot (WithTop Ordinal.{u})) := by
    rw [f.quotKerEquivRange.symm.krullDim_eq]
    exact hcrit_quot (LinearMap.ker f) hker_ne
  have hquot_range_lt : Module.krullDim R (C₀ ⧸ LinearMap.range f) <
      ((β : WithTop Ordinal.{u}) : WithBot (WithTop Ordinal.{u})) :=
    hcrit_quot (LinearMap.range f) hrange_ne
  have hlt : Module.krullDim R C₀ <
      ((β : WithTop Ordinal.{u}) : WithBot (WithTop Ordinal.{u})) := by
    rw [(LinearMap.range f).krullDim_eq_max_quotient]
    exact max_lt hrange_lt hquot_range_lt
  exact hlt.ne hC₀_krull

/-- **Gordon–Robson's theorem (1973)**: every semiprime ring with left Krull dimension is a left
Goldie ring. -/
theorem IsSemiprimeRing.isLeftGoldieRing_of_hasLeftKrullDim (hsp : IsSemiprimeRing R)
    (hK : Ring.HasLeftKrullDim R) : IsLeftGoldieRing R :=
  Ring.isLeftGoldieRing_of_hasFiniteGoldieDim_of_isLeftNonsingular
    (Ring.hasFiniteGoldieDim_of_hasLeftKrullDim hK)
    (hsp.isLeftNonsingular_of_hasLeftKrullDim hK)

end GordonRobson

/-! ### Strict Class-Containment Witnesses -/

section Witnesses

/-- Over any field `K`, the polynomial ring `MvPolynomial ℕ K` in countably many indeterminates is
a semiprime left Goldie ring (being a commutative integral domain). -/
theorem MvPolynomial.isSemiprimeRing_and_isLeftGoldieRing_nat (K : Type u) [Field K] :
    IsSemiprimeRing (MvPolynomial ℕ K) ∧ IsLeftGoldieRing (MvPolynomial ℕ K) :=
  ⟨isSemiprimeRing_of_isDomain,
    isLeftGoldieRing_of_isLeftOreDomain IsLeftOreDomain.of_commSemiring⟩

/-- Strict class-containment witness: `MvPolynomial ℕ ℚ` is a nontrivial semiprime left Goldie ring
that does not have left Krull dimension. -/
theorem exists_isSemiprimeRing_isLeftGoldieRing_not_hasLeftKrullDim :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R),
      IsSemiprimeRing R ∧ IsLeftGoldieRing R ∧ ¬ Ring.HasLeftKrullDim R :=
  ⟨MvPolynomial ℕ ℚ, inferInstance, inferInstance,
    (MvPolynomial.isSemiprimeRing_and_isLeftGoldieRing_nat ℚ).1,
    (MvPolynomial.isSemiprimeRing_and_isLeftGoldieRing_nat ℚ).2,
    Ring.not_hasLeftKrullDim_mvPolynomial_nat ℚ⟩

/-- Joint non-vacuity witness for Gordon–Robson's theorem: `ℤ` is a nontrivial semiprime ring with
left Krull dimension. -/
theorem exists_isSemiprimeRing_hasLeftKrullDim :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R),
      IsSemiprimeRing R ∧ Ring.HasLeftKrullDim R :=
  ⟨ℤ, inferInstance, inferInstance, isSemiprimeRing_int, Ring.hasLeftKrullDim_int⟩

/-- Noncommutative joint non-vacuity witness for Gordon–Robson's theorem: `Matrix (Fin 2) (Fin 2) ℤ`
is a nontrivial noncommutative semiprime ring with left Krull dimension. -/
theorem exists_noncomm_isSemiprimeRing_hasLeftKrullDim :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R),
      (∃ a b : R, a * b ≠ b * a) ∧ IsSemiprimeRing R ∧ Ring.HasLeftKrullDim R := by
  refine ⟨Matrix (Fin 2) (Fin 2) ℤ, inferInstance, inferInstance, ?_,
    isSemiprimeRing_matrix_int, ?_⟩
  · let a : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
    let b : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
    refine ⟨a, b, fun h ↦ ?_⟩
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ ↦ M 0 0) h
    simp [a, b, Matrix.mul_apply] at h00
  · have hnoeth : IsNoetherian ℤ (Matrix (Fin 2) (Fin 2) ℤ) :=
      isNoetherian_of_isNoetherianRing_of_finite ℤ (Matrix (Fin 2) (Fin 2) ℤ)
    have hK_int : Module.HasKrullDim ℤ (Matrix (Fin 2) (Fin 2) ℤ) :=
      @Module.hasKrullDim_of_isNoetherian ℤ (Matrix (Fin 2) (Fin 2) ℤ) _ _ _ hnoeth
    exact Ring.hasLeftKrullDim_iff.mpr hK_int.of_restrictScalars

end Witnesses
