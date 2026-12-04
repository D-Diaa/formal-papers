module

public import PaperLib.GroupTheory.AsymptoticRigidity.Trofimov.WolfEigenvalue

/-!
# Virtual Nilpotency of Weakly Polynomial Cyclic Extensions

Pure-proof under standard Lean axioms that a finitely generated group `Γ` of weakly polynomial
growth fitting into a
short exact sequence `1 → N → Γ → ℤ → 1` with `N` finitely generated and virtually nilpotent is
itself virtually nilpotent.
-/

@[expose] public section

open Set Finset BigOperators Polynomial
open scoped Pointwise commutatorElement

section SemidirectCyclicNilpotent

/-- Conjugation automorphism `n ↦ g * n * g⁻¹` on a normal subgroup `N ◁ G`. -/
private def conjAutOfNormal {G : Type*} [Group G] (N : Subgroup G) [hN : N.Normal] (g : G) :
    N ≃* N where
  toFun n := ⟨g * n.1 * g⁻¹, hN.conj_mem n.1 n.2 g⟩
  invFun n := ⟨g⁻¹ * n.1 * g, by simpa [inv_inv] using hN.conj_mem n.1 n.2 g⁻¹⟩
  left_inv n := Subtype.ext (by group)
  right_inv n := Subtype.ext (by group)
  map_mul' x y := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

/-- Difference endomorphism `u ↦ α^q(u) * u⁻¹` on a commutative group. -/
private def conjDiffHom {L : Type*} [CommGroup L] (α : L ≃* L) (q : ℕ) : L →* L where
  toFun u := (α ^ q) u * u⁻¹
  map_one' := by simp
  map_mul' u v := by
    rw [map_mul, mul_inv]
    exact mul_mul_mul_comm _ _ _ _

/-- Inclusion of `N` into `N ⊔ Subgroup.zpowers g`. -/
private def inclNormalSup {G : Type*} [Group G] (N : Subgroup G) (g : G) :
    N →* ↥(N ⊔ Subgroup.zpowers g) where
  toFun n := ⟨n.1, Subgroup.mem_sup_left n.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Extract a characteristic finite-index nilpotent subgroup `N₀ ≤ N`, normal in `Γ`. -/
private lemma exists_char_nilpotent_finiteIndex {Γ : Type*} [Group Γ]
    (N : Subgroup Γ) [hN : N.Normal] (hN_fg : Group.FG N)
    (hN_vn : Group.IsVirtuallyNilpotent N) :
    ∃ (N₀ : Subgroup Γ) (c : ℕ),
      N₀ ≤ N ∧ N₀.Normal ∧ (N₀.subgroupOf N).FiniteIndex ∧ Group.IsNilpotentOfStep N₀ c := by
  classical
  obtain ⟨P, c, hP_fi, hP_step⟩ :=
    (Group.isVirtuallyNilpotent_iff_exists_isNilpotentOfStep N).mp hN_vn
  let m : ℕ := P.index
  have hHom_fin : Finite (N →* Equiv.Perm (Fin m)) := by
    obtain ⟨_, T, -, hT⟩ := Group.fg_iff'.mp hN_fg
    let res : (N →* Equiv.Perm (Fin m)) → (T → Equiv.Perm (Fin m)) := fun φ x ↦ φ x.1
    have hres_inj : Function.Injective res := fun φ₁ φ₂ hEq ↦ by
      refine MonoidHom.ext fun x ↦ ?_
      have hx : x ∈ Subgroup.closure (T : Set N) := hT.symm ▸ trivial
      exact Subgroup.closure_induction (p := fun y _ ↦ φ₁ y = φ₂ y)
        (fun y hy ↦ congrFun hEq ⟨y, hy⟩) (by simp)
        (fun a b _ _ ha hb ↦ by simp [ha, hb])
        (fun a _ ha ↦ by simp [ha]) hx
    exact Finite.of_injective res hres_inj
  let N₀_sub : Subgroup N := ⨅ (φ : N →* Equiv.Perm (Fin m)), φ.ker
  have hN₀_le_P : N₀_sub ≤ P := by
    have : Finite (N ⧸ P) := Subgroup.finite_quotient_of_finiteIndex
    let eQ : (N ⧸ P) ≃ Fin m := Finite.equivFinOfCardEq rfl
    let φ₀ : N →* Equiv.Perm (Fin m) :=
      { toFun := fun n ↦
          { toFun := fun i ↦ eQ (n • eQ.symm i)
            invFun := fun i ↦ eQ (n⁻¹ • eQ.symm i)
            left_inv := fun i ↦ by simp [inv_smul_smul]
            right_inv := fun i ↦ by simp [smul_inv_smul] }
        map_one' := by ext i; simp
        map_mul' := fun a b ↦ by ext i; simp [mul_smul] }
    intro n hn
    have hker : φ₀ n = 1 := (Subgroup.mem_iInf.mp hn) φ₀
    have hfix := congrFun (congrArg DFunLike.coe hker) (eQ (QuotientGroup.mk 1 : N ⧸ P))
    have h1 : n • (QuotientGroup.mk 1 : N ⧸ P) = QuotientGroup.mk 1 :=
      eQ.injective (by simpa [φ₀] using hfix)
    have hmk : (QuotientGroup.mk n : N ⧸ P) = QuotientGroup.mk 1 := by simpa using h1
    simpa using QuotientGroup.eq.mp hmk.symm
  have hN₀_fi : N₀_sub.FiniteIndex := by
    let prodHom : N →* (∀ _ : N →* Equiv.Perm (Fin m), Equiv.Perm (Fin m)) :=
      MonoidHom.pi fun φ ↦ φ
    have hker_eq : prodHom.ker = N₀_sub := by
      ext n
      simp only [MonoidHom.mem_ker, prodHom, Subgroup.mem_iInf, N₀_sub]
      exact ⟨fun h φ ↦ congrFun h φ, fun h ↦ funext h⟩
    let inj : N ⧸ N₀_sub → (∀ _ : N →* Equiv.Perm (Fin m), Equiv.Perm (Fin m)) :=
      Quotient.lift prodHom fun a b hab ↦ by
        have hab' : a⁻¹ * b ∈ N₀_sub := QuotientGroup.leftRel_apply.mp hab
        rw [← hker_eq, MonoidHom.mem_ker, map_mul, map_inv] at hab'
        exact inv_mul_eq_one.mp hab'
    have hinj : Function.Injective inj := fun x y hxy ↦ by
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      apply QuotientGroup.eq.mpr
      rw [← hker_eq, MonoidHom.mem_ker, map_mul, map_inv]
      exact inv_mul_eq_one.mpr hxy
    have : Finite (N ⧸ N₀_sub) := Finite.of_injective inj hinj
    exact Subgroup.finiteIndex_of_finite_quotient
  have hN₀_step : Group.IsNilpotentOfStep N₀_sub c := by
    let e : N₀_sub ≃* N₀_sub.subgroupOf P :=
      { toFun := fun x ↦ ⟨⟨x.1, hN₀_le_P x.2⟩, x.2⟩
        invFun := fun y ↦ ⟨y.1.1, y.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    exact (Group.isNilpotentOfStep_congr e).mpr (hP_step.subgroup (N₀_sub.subgroupOf P))
  let N₀ : Subgroup Γ := N₀_sub.map N.subtype
  have hN₀_le : N₀ ≤ N := by
    rintro x ⟨a, -, rfl⟩; exact a.2
  have hN₀_norm : N₀.Normal := by
    refine ⟨fun x hx g ↦ ?_⟩
    rcases hx with ⟨a, ha, rfl⟩
    let conjG := conjAutOfNormal N g
    refine ⟨conjG a, Subgroup.mem_iInf.mpr fun φ ↦ ?_, rfl⟩
    exact (Subgroup.mem_iInf.mp ha) (φ.comp conjG.toMonoidHom)
  have hN₀_sub_eq : N₀.subgroupOf N = N₀_sub := by
    ext a
    simp only [Subgroup.mem_subgroupOf, N₀, Subgroup.mem_map, Subgroup.coe_subtype]
    exact ⟨fun ⟨b, hb, hba⟩ ↦ (Subtype.ext hba) ▸ hb, fun ha ↦ ⟨a, ha, rfl⟩⟩
  have hN₀_equiv : N₀_sub ≃* N₀ :=
    { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y ↦ ⟨⟨y.1, hN₀_le y.2⟩, by
        rcases y.2 with ⟨a, ha, haeq⟩
        have heq : (⟨y.1, hN₀_le y.2⟩ : N) = a := Subtype.ext haeq.symm
        rwa [heq]⟩
      left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ ↦ Subtype.ext rfl
      map_mul' := fun _ _ ↦ Subtype.ext rfl }
  refine ⟨N₀, c, hN₀_le, hN₀_norm, hN₀_sub_eq.symm ▸ hN₀_fi,
    (Group.isNilpotentOfStep_congr hN₀_equiv).mp hN₀_step⟩

/-- On each lower central factor `L_k` (`k ≥ 1`) of `N₁ ◁ Γ₁`, weakly polynomial growth of `Γ₁`
yields a positive power `q_k` such that `u ↦ α^{q_k}(u) * u⁻¹` is nilpotent on `L_k`. -/
private lemma exists_unipotent_pow_on_lowerCentralFactor
    {Γ₁ : Type*} [Group Γ₁] {S₁ : Set Γ₁}
    (hS₁ : Group.IsFiniteSymmGenSet S₁) (hweak₁ : Group.HasWeaklyPolynomialGrowthSet S₁)
    (N₁ : Subgroup Γ₁) [hN₁_norm : N₁.Normal] (hN₁_fg : Group.FG N₁)
    (t₁ : Γ₁) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (q_k r_k : ℕ), 0 < q_k ∧
      ∀ y : PaperLib.Group.LowerCentralFactor N₁ k,
        (@conjDiffHom _ (PaperLib.Group.commGroupLowerCentralFactor N₁ k)
          (PaperLib.Group.LowerCentralFactor.mapEquiv
            (conjAutOfNormal N₁ t₁) k) q_k)^[r_k + 1] y = 1 := by
  classical
  let τ : N₁ ≃* N₁ := conjAutOfNormal N₁ t₁
  let L := PaperLib.Group.LowerCentralFactor N₁ k
  let _ : CommGroup L := PaperLib.Group.commGroupLowerCentralFactor N₁ k
  have : Group.FG L := PaperLib.Group.fg_lowerCentralFactor N₁ hk
  obtain ⟨T, _, finT, ⟨e⟩⟩ := PaperLib.Group.exists_mulEquiv_pi_int_prod_finite L
  let r : ℕ := PaperLib.Group.mulTorsionFreeRank L
  let α : L ≃* L := PaperLib.Group.LowerCentralFactor.mapEquiv τ k
  let β : ((Fin r → Multiplicative ℤ) × T) ≃* ((Fin r → Multiplicative ℤ) × T) :=
    e.symm.trans (α.trans e)
  have hβ_tor : ∀ x : T, (β (1, x)).1 = 1 := fun x ↦ by
    let _ : Fintype T := Fintype.ofFinite T
    have hord : x ^ Nat.card T = 1 := by
      rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
    have hpow : (β (1, x)).1 ^ Nat.card T = 1 := by
      have h1 : β ((1, x) ^ Nat.card T) = (1, 1) := by
        rw [Prod.pow_def, one_pow, hord]; exact map_one β
      have h2 : ((β (1, x)) ^ Nat.card T).1 = 1 := by
        rw [← map_pow]; exact congrArg Prod.fst h1
      rw [Prod.pow_def] at h2
      exact h2
    ext i
    have hi : ((β (1, x)).1 i) ^ Nat.card T = 1 := congrFun hpow i
    have hadd : (Nat.card T : ℤ) * Multiplicative.toAdd ((β (1, x)).1 i) = 0 := by
      simpa [nsmul_eq_mul] using congrArg Multiplicative.toAdd hi
    have h0 : Multiplicative.toAdd ((β (1, x)).1 i) = 0 :=
      (mul_eq_zero.mp hadd).resolve_left (Nat.cast_ne_zero.mpr (Nat.card_pos (α := T)).ne')
    exact Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)
  have hβinv_tor : ∀ x : T, (β.symm (1, x)).1 = 1 := fun x ↦ by
    let _ : Fintype T := Fintype.ofFinite T
    have hord : x ^ Nat.card T = 1 := by
      rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
    have hpow : (β.symm (1, x)).1 ^ Nat.card T = 1 := by
      have h1 : β.symm ((1, x) ^ Nat.card T) = (1, 1) := by
        rw [Prod.pow_def, one_pow, hord]; exact map_one β.symm
      have h2 : ((β.symm (1, x)) ^ Nat.card T).1 = 1 := by
        rw [← map_pow]; exact congrArg Prod.fst h1
      rw [Prod.pow_def] at h2
      exact h2
    ext i
    have hi : ((β.symm (1, x)).1 i) ^ Nat.card T = 1 := congrFun hpow i
    have hadd : (Nat.card T : ℤ) * Multiplicative.toAdd ((β.symm (1, x)).1 i) = 0 := by
      simpa [nsmul_eq_mul] using congrArg Multiplicative.toAdd hi
    have h0 : Multiplicative.toAdd ((β.symm (1, x)).1 i) = 0 :=
      (mul_eq_zero.mp hadd).resolve_left (Nat.cast_ne_zero.mpr (Nat.card_pos (α := T)).ne')
    exact Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)
  let std : Fin r → (Fin r → Multiplicative ℤ) := fun j l ↦
    if l = j then Multiplicative.ofAdd 1 else 1
  let M : Matrix (Fin r) (Fin r) ℤ :=
    fun i j ↦ Multiplicative.toAdd ((β (std j, 1)).1 i)
  let M_inv : Matrix (Fin r) (Fin r) ℤ :=
    fun i j ↦ Multiplicative.toAdd ((β.symm (std j, 1)).1 i)
  let p_vec : (Fin r → Multiplicative ℤ) × T → (Fin r → ℤ) :=
    fun u i ↦ Multiplicative.toAdd (u.1 i)
  let evalFstHom : Fin r → (((Fin r → Multiplicative ℤ) × T) →* Multiplicative ℤ) :=
    fun i ↦ (Pi.evalMonoidHom (fun _ : Fin r ↦ Multiplicative ℤ) i).comp (MonoidHom.fst _ _)
  let sndHom : ((Fin r → Multiplicative ℤ) × T) →* T :=
    MonoidHom.snd _ _
  have hp_vec_mul : ∀ u v, p_vec (u * v) = p_vec u + p_vec v := fun u v ↦ by
    ext i; simp [p_vec]
  have hprod_std : ∀ v : Fin r → Multiplicative ℤ,
      (v, (1 : T)) = ∏ j : Fin r, ((std j, (1 : T)) ^ Multiplicative.toAdd (v j)) := fun v ↦ by
    apply Prod.ext
    · ext i
      change evalFstHom i (v, (1 : T)) = evalFstHom i (∏ j : Fin r, _)
      rw [map_prod]
      rw [Finset.prod_eq_single i]
      · rw [map_zpow]
        change v i = (std i i) ^ Multiplicative.toAdd (v i)
        apply Multiplicative.toAdd.injective
        simp [std]
      · intro j _ hji
        rw [map_zpow]
        change (std j i) ^ Multiplicative.toAdd (v j) = 1
        simp [std, hji.symm]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    · change sndHom (v, (1 : T)) = sndHom (∏ j : Fin r, _)
      rw [map_prod]
      simp [sndHom]
  have hβ_vec : ∀ u : (Fin r → Multiplicative ℤ) × T, p_vec (β u) = M.mulVec (p_vec u) :=
    fun u ↦ by
      have hu : u = (u.1, 1) * (1, u.2) := by ext <;> simp
      have htor0 : p_vec (β (1, u.2)) = 0 := by
        ext i; simp [p_vec, hβ_tor u.2]
      conv_lhs => rw [hu, map_mul, hp_vec_mul, htor0, add_zero, hprod_std u.1, map_prod]
      ext i
      change Multiplicative.toAdd
          (evalFstHom i (∏ j, β ((std j, 1) ^ Multiplicative.toAdd (u.1 j)))) =
        M.mulVec (p_vec u) i
      rw [map_prod, toAdd_prod]
      simp only [map_zpow, toAdd_zpow, zsmul_eq_mul, Matrix.mulVec, dotProduct, M, p_vec]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change Multiplicative.toAdd (u.1 j) * Multiplicative.toAdd ((β (std j, 1)).1 i) = _
      exact mul_comm _ _
  have hβinv_vec : ∀ u : (Fin r → Multiplicative ℤ) × T,
      p_vec (β.symm u) = M_inv.mulVec (p_vec u) := fun u ↦ by
    have hu : u = (u.1, 1) * (1, u.2) := by ext <;> simp
    have htor0 : p_vec (β.symm (1, u.2)) = 0 := by
      ext i; simp [p_vec, hβinv_tor u.2]
    conv_lhs => rw [hu, map_mul, hp_vec_mul, htor0, add_zero, hprod_std u.1, map_prod]
    ext i
    change Multiplicative.toAdd
        (evalFstHom i (∏ j, β.symm ((std j, 1) ^ Multiplicative.toAdd (u.1 j)))) =
      M_inv.mulVec (p_vec u) i
    rw [map_prod, toAdd_prod]
    simp only [map_zpow, toAdd_zpow, zsmul_eq_mul, Matrix.mulVec, dotProduct, M_inv, p_vec]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change Multiplicative.toAdd (u.1 j) * Multiplicative.toAdd ((β.symm (std j, 1)).1 i) = _
    exact mul_comm _ _
  have hMinv : M * M_inv = 1 := by
    ext i j
    have h1 := congrFun (hβ_vec (β.symm (std j, 1))) i
    rw [MulEquiv.apply_symm_apply, hβinv_vec, Matrix.mulVec_mulVec] at h1
    have hstd : p_vec (std j, 1) = Pi.single j (1 : ℤ) := by
      ext l; by_cases hlj : l = j <;> simp [p_vec, std, hlj]
    rw [hstd] at h1
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h1.symm
  let pL : ↥(Group.lowerCentralSeriesOne N₁ k) → (Fin r → ℤ) :=
    fun x ↦ p_vec (e (QuotientGroup.mk x))
  have hpL_one : pL 1 = 0 := by
    ext i
    dsimp only [pL, p_vec]
    rw [QuotientGroup.mk_one, map_one]
    simp
  have hpL_mul : ∀ x y, pL (x * y) = pL x + pL y := fun x y ↦ by
    dsimp only [pL]; rw [QuotientGroup.mk_mul, map_mul, hp_vec_mul]
  have hpL_conj : ∀ (x x' : ↥(Group.lowerCentralSeriesOne N₁ k)),
      (x'.1 : Γ₁) = t₁ * x.1.1 * t₁⁻¹ → pL x' = M.mulVec (pL x) := by
    intro x x' hx'
    have heqx : x' = PaperLib.Group.lowerCentralSubgroupEquiv τ k x :=
      Subtype.ext (Subtype.ext hx')
    rw [heqx]
    dsimp only [pL]
    have hmk : QuotientGroup.mk (PaperLib.Group.lowerCentralSubgroupEquiv τ k x) =
        α (QuotientGroup.mk x) := (PaperLib.Group.LowerCentralFactor.mapEquiv_mk τ k x).symm
    rw [hmk]
    have hβe : e (α (QuotientGroup.mk x)) = β (e (QuotientGroup.mk x)) := by
      change e (α (QuotientGroup.mk x)) = e (α (e.symm (e (QuotientGroup.mk x))))
      rw [MulEquiv.symm_apply_apply]
    rw [hβe, hβ_vec]
  have hpL_basis : ∀ i : Fin r, ∃ b : ↥(Group.lowerCentralSeriesOne N₁ k),
      pL b = Pi.single i (1 : ℤ) := fun i ↦ by
    obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (e.symm (std i, 1))
    refine ⟨b, ?_⟩
    dsimp only [pL]
    rw [hb, MulEquiv.apply_symm_apply]
    ext l; by_cases hli : l = i <;> simp [p_vec, std, hli]
  have hroots : ∀ z : ℂ, Polynomial.IsRoot (M.charpoly.map (Int.castRingHom ℂ)) z → ‖z‖ ≤ 1 :=
    fun z hz ↦ norm_le_one_of_root_charpoly_of_weaklyPolynomial hS₁ hweak₁ N₁ t₁ k r M pL
      hpL_one hpL_mul hpL_conj hpL_basis z hz
  obtain ⟨q₀, hq₀_pos, hMq₀⟩ := exists_unipotent_pow_of_roots_norm_le_one M M_inv hMinv hroots
  let β_tor : Equiv.Perm T :=
    { toFun := fun x ↦ (β (1, x)).2
      invFun := fun x ↦ (β.symm (1, x)).2
      left_inv := fun x ↦ by
        have h1 : β (1, x) = (1, (β (1, x)).2) := Prod.ext (hβ_tor x) rfl
        have h2 : β.symm (1, (β (1, x)).2) = (1, x) := by rw [← h1, MulEquiv.symm_apply_apply]
        exact congrArg Prod.snd h2
      right_inv := fun x ↦ by
        have h1 : β.symm (1, x) = (1, (β.symm (1, x)).2) := Prod.ext (hβinv_tor x) rfl
        have h2 : β (1, (β.symm (1, x)).2) = (1, x) := by rw [← h1, MulEquiv.apply_symm_apply]
        exact congrArg Prod.snd h2 }
  let q_k : ℕ := q₀ * (Nat.card T).factorial
  have hqk_pos : 0 < q_k := Nat.mul_pos hq₀_pos (Nat.factorial_pos _)
  have hMqk : (M ^ q_k - 1) ^ r = 0 :=
    matrix_pow_sub_one_pow_eq_zero_of_dvd M hMq₀ (dvd_mul_right q₀ _)
  have hβ_pow_tor : ∀ (n : ℕ) (x : T), (β ^ n) (1, x) = (1, (β_tor ^ n) x) := by
    intro n
    induction n with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [pow_succ', pow_succ']
      change β ((β ^ n) (1, x)) = (1, β_tor ((β_tor ^ n) x))
      rw [ih x]
      exact Prod.ext (hβ_tor _) rfl
  have hβ_tor_pow : β_tor ^ q_k = 1 := by
    let _ : Fintype T := Fintype.ofFinite T
    have hord : β_tor ^ (Nat.card T).factorial = 1 := by
      have h1 : β_tor ^ Fintype.card (Equiv.Perm T) = 1 := pow_card_eq_one
      rwa [Fintype.card_perm, ← Nat.card_eq_fintype_card] at h1
    rw [show q_k = (Nat.card T).factorial * q₀ from mul_comm _ _, pow_mul, hord, one_pow]
  have hβ_pow_vec : ∀ (n : ℕ) (u : (Fin r → Multiplicative ℤ) × T),
      p_vec ((β ^ n) u) = (M ^ n).mulVec (p_vec u) := by
    intro n
    induction n with
    | zero => intro u; simp
    | succ n ih =>
      intro u
      rw [pow_succ']
      change p_vec (β ((β ^ n) u)) = _
      rw [hβ_vec, ih, pow_succ', Matrix.mulVec_mulVec]
  refine ⟨q_k, r, hqk_pos, fun y ↦ ?_⟩
  let δ : L →* L := conjDiffHom α q_k
  have hα_pow_e : ∀ (n : ℕ) (u : L), e ((α ^ n) u) = (β ^ n) (e u) := by
    intro n
    induction n with
    | zero => intro u; simp
    | succ n ih =>
      intro u
      rw [pow_succ', pow_succ']
      change e (α ((α ^ n) u)) = β ((β ^ n) (e u))
      rw [← ih u]
      change e (α ((α ^ n) u)) = e (α (e.symm (e ((α ^ n) u))))
      rw [MulEquiv.symm_apply_apply]
  have hp_δ : ∀ (j : ℕ) (u : L), p_vec (e (δ^[j] u)) = ((M ^ q_k - 1) ^ j).mulVec (p_vec (e u)) :=
    by
      intro j
      induction j with
      | zero => intro u; simp
      | succ j ih =>
        intro u
        rw [Function.iterate_succ_apply']
        have hstep : ∀ v : L, p_vec (e (δ v)) = (M ^ q_k - 1).mulVec (p_vec (e v)) := fun v ↦ by
          change p_vec (e ((α ^ q_k) v * v⁻¹)) = _
          rw [map_mul, map_inv, hp_vec_mul, hα_pow_e, hβ_pow_vec]
          have hinv : p_vec ((e v)⁻¹) = -p_vec (e v) := by
            ext i; simp [p_vec]
          rw [hinv, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_add_neg]
        rw [hstep, ih, pow_succ', Matrix.mulVec_mulVec]
  have htr_r : (e (δ^[r] y)).1 = 1 := by
    have h0 : p_vec (e (δ^[r] y)) = 0 := by rw [hp_δ, hMqk, Matrix.zero_mulVec]
    ext i
    have hi : Multiplicative.toAdd ((e (δ^[r] y)).1 i) = 0 := congrFun h0 i
    exact Multiplicative.toAdd.injective (hi.trans toAdd_one.symm)
  change δ^[r + 1] y = 1
  rw [Function.iterate_succ_apply']
  have htor_y : e (δ^[r] y) = (1, (e (δ^[r] y)).2) := Prod.ext htr_r rfl
  apply e.injective
  change e ((α ^ q_k) (δ^[r] y) * (δ^[r] y)⁻¹) = e 1
  rw [map_mul, map_inv, map_one, hα_pow_e, htor_y, hβ_pow_tor, hβ_tor_pow]
  simp

/-- If `u ↦ α^{q_k}(u) * u⁻¹` is nilpotent on `L_k = γ_k(N₁) / γ_{k+1}(N₁)` and `q_k ∣ Q`, then
any term of the lower central series of `Γ₂ = N₁ ⊔ ⟨t₁^Q⟩` inside `γ_k(N₁)` descends into
`γ_{k+1}(N₁)` after finitely many steps. -/
private lemma lowerCentralSeriesOne_drop_of_unipotent_factor
    {Γ₁ : Type*} [Group Γ₁] (N₁ : Subgroup Γ₁) [hN₁_norm : N₁.Normal]
    (t₁ : Γ₁) (Q : ℕ) (k : ℕ) (hk : 1 ≤ k) (q_k r_k : ℕ) (hdvd : q_k ∣ Q)
    (hδ_nil : ∀ y : PaperLib.Group.LowerCentralFactor N₁ k,
      (@conjDiffHom _ (PaperLib.Group.commGroupLowerCentralFactor N₁ k)
        (PaperLib.Group.LowerCentralFactor.mapEquiv (conjAutOfNormal N₁ t₁) k) q_k)^[r_k + 1] y = 1)
    (n : ℕ) (hn : 1 ≤ n)
    (hle_k : Group.lowerCentralSeriesOne ↥(N₁ ⊔ Subgroup.zpowers (t₁ ^ Q)) n ≤
      (Group.lowerCentralSeriesOne N₁ k).map (inclNormalSup N₁ (t₁ ^ Q))) :
    ∃ n' : ℕ, 1 ≤ n' ∧
      Group.lowerCentralSeriesOne ↥(N₁ ⊔ Subgroup.zpowers (t₁ ^ Q)) n' ≤
        (Group.lowerCentralSeriesOne N₁ (k + 1)).map (inclNormalSup N₁ (t₁ ^ Q)) := by
  let t₀ : Γ₁ := t₁ ^ Q
  let Γ₂ : Subgroup Γ₁ := N₁ ⊔ Subgroup.zpowers t₀
  let ι : N₁ →* Γ₂ := inclNormalSup N₁ t₀
  let t₂ : Γ₂ := ⟨t₀, Subgroup.mem_sup_right (Subgroup.mem_zpowers t₀)⟩
  let G_ser : ℕ → Subgroup Γ₂ := fun j ↦ (Group.lowerCentralSeriesOne N₁ j).map ι
  have hΓ₂_decomp : ∀ g : Γ₂, ∃ (m_n : N₁) (z : ℤ), g = ι m_n * t₂ ^ z := fun g ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := mem_sup_of_normal g.2
    rcases hb with ⟨z, rfl⟩
    refine ⟨⟨a, ha⟩, z, Subtype.ext ?_⟩
    simpa [ι, inclNormalSup, t₂] using hab
  let τ : N₁ ≃* N₁ := conjAutOfNormal N₁ t₁
  let L := PaperLib.Group.LowerCentralFactor N₁ k
  let _ : CommGroup L := PaperLib.Group.commGroupLowerCentralFactor N₁ k
  let α : L ≃* L := PaperLib.Group.LowerCentralFactor.mapEquiv τ k
  let θ : L ≃* L := α ^ Q
  let δ : L →* L := conjDiffHom α Q
  let δ_fac : L →* L := conjDiffHom α q_k
  rcases hdvd with ⟨aQ, haQ⟩
  have hδ_comm_α : ∀ (m_e : ℕ) (u : L), δ_fac ((α ^ m_e) u) = (α ^ m_e) (δ_fac u) := by
    intro m_e u
    change (α ^ q_k) ((α ^ m_e) u) * ((α ^ m_e) u)⁻¹ = (α ^ m_e) ((α ^ q_k) u * u⁻¹)
    rw [map_mul, map_inv]
    have hcomm_pow : (α ^ q_k) ((α ^ m_e) u) = (α ^ m_e) ((α ^ q_k) u) := by
      change ((α ^ q_k) * (α ^ m_e)) u = ((α ^ m_e) * (α ^ q_k)) u
      rw [← pow_add, ← pow_add, add_comm q_k m_e]
    rw [hcomm_pow]
  have hδ_in_range : ∀ (j : ℕ) (u : L),
      (∃ v : L, δ_fac^[j] v = u) → ∃ v' : L, δ_fac^[j + 1] v' = δ u := by
    intro j u ⟨v, hv⟩
    have htele : ∀ (m_e : ℕ) (w : L),
        ∃ z : L, δ_fac z = (α ^ (q_k * m_e)) w * w⁻¹ ∧
          (∀ l : ℕ, (∃ v₀, δ_fac^[l] v₀ = w) → ∃ v₀', δ_fac^[l] v₀' = z) := by
      intro m_e
      induction m_e with
      | zero =>
        intro w
        have h1 : ∀ l : ℕ, δ_fac^[l] 1 = 1 := fun l ↦ by
          induction l with
          | zero => rfl
          | succ l ihl => rw [Function.iterate_succ_apply', ihl, map_one]
        exact ⟨1, by simp, fun l _ ↦ ⟨1, h1 l⟩⟩
      | succ m_e ihm =>
        intro w
        obtain ⟨z₀, hz₀, hz₀_im⟩ := ihm w
        let w_shift := (α ^ (q_k * m_e)) w
        refine ⟨w_shift * z₀, ?_, fun l ⟨v₀, hv₀⟩ ↦ ?_⟩
        · rw [map_mul, hz₀]
          change ((α ^ q_k) ((α ^ (q_k * m_e)) w) * ((α ^ (q_k * m_e)) w)⁻¹) *
              ((α ^ (q_k * m_e)) w * w⁻¹) = _
          have hmul_p : (α ^ q_k) ((α ^ (q_k * m_e)) w) = (α ^ (q_k * (m_e + 1))) w := by
            change ((α ^ q_k) * (α ^ (q_k * m_e))) w = _
            rw [← pow_add, show q_k + q_k * m_e = q_k * (m_e + 1) by ring]
          rw [hmul_p]
          group
        · obtain ⟨v₀', hv₀'⟩ := hz₀_im l ⟨v₀, hv₀⟩
          refine ⟨(α ^ (q_k * m_e)) v₀ * v₀', ?_⟩
          have hit_mul : ∀ (l' : ℕ) (x y : L),
              δ_fac^[l'] (x * y) = δ_fac^[l'] x * δ_fac^[l'] y := fun l' ↦ by
            induction l' with
            | zero => intro x y; rfl
            | succ l' ihl' =>
              intro x y; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                Function.iterate_succ_apply', ihl', map_mul]
          have hit_α : ∀ (l' : ℕ) (x : L),
              δ_fac^[l'] ((α ^ (q_k * m_e)) x) = (α ^ (q_k * m_e)) (δ_fac^[l'] x) := fun l' ↦ by
            induction l' with
            | zero => intro x; rfl
            | succ l' ihl' =>
              intro x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
                ihl', hδ_comm_α]
          rw [hit_mul, hit_α, hv₀, hv₀']
    obtain ⟨z, hz, hz_im⟩ := htele aQ u
    obtain ⟨v', hv'⟩ := hz_im j ⟨v, hv⟩
    refine ⟨v', ?_⟩
    rw [Function.iterate_succ_apply', hv', hz]
    change (α ^ (q_k * aQ)) u * u⁻¹ = (α ^ Q) u * u⁻¹
    rw [haQ]
  have hδ_nil_Q : ∀ u : L, δ^[r_k + 1] u = 1 := by
    have hsub_it : ∀ (j : ℕ) (u : L), ∃ v : L, δ_fac^[j] v = δ^[j] u := by
      intro j
      induction j with
      | zero => intro u; exact ⟨u, rfl⟩
      | succ j ih =>
        intro u
        rw [Function.iterate_succ_apply']
        exact hδ_in_range j (δ^[j] u) (ih u)
    intro u
    obtain ⟨v, hv⟩ := hsub_it (r_k + 1) u
    rw [← hv]
    exact hδ_nil v
  let δ_hom : ℕ → (L →* L) := Nat.rec (MonoidHom.id L) fun _ rec ↦ δ.comp rec
  have hδ_hom_apply : ∀ j u, δ_hom j u = δ^[j] u := fun j ↦ by
    induction j with
    | zero => intro u; rfl
    | succ j ih =>
      intro u; change δ (δ_hom j u) = δ^[j + 1] u
      rw [ih, Function.iterate_succ_apply']
  let πk : ↥(Group.lowerCentralSeriesOne N₁ k) →* L := QuotientGroup.mk' _
  let inc_k : ↥(Group.lowerCentralSeriesOne N₁ k) →* Γ₂ :=
    ι.comp (Group.lowerCentralSeriesOne N₁ k).subtype
  let W : ℕ → Subgroup Γ₂ := fun j ↦ (((δ_hom j).range).comap πk).map inc_k
  have hW_zero : W 0 = G_ser k := by
    have hid : (δ_hom 0).range = ⊤ := eq_top_iff.mpr fun u _ ↦ ⟨u, rfl⟩
    ext g
    simp only [W, G_ser, hid, Subgroup.comap_top, Subgroup.mem_map,
      Subgroup.mem_top, true_and, inc_k, MonoidHom.comp_apply, Subgroup.coe_subtype]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, x.2, hx⟩, fun ⟨x, hx, hgx⟩ ↦ ⟨⟨x, hx⟩, hgx⟩⟩
  have hW_end : W (r_k + 1) = G_ser (k + 1) := by
    have hrange_bot : (δ_hom (r_k + 1)).range = ⊥ := by
      ext u
      simp only [MonoidHom.mem_range, Subgroup.mem_bot, hδ_hom_apply]
      exact ⟨fun ⟨v, hv⟩ ↦ hv.symm.trans (hδ_nil_Q v), fun h ↦ ⟨1, by rw [hδ_nil_Q, h]⟩⟩
    ext g
    simp only [W, G_ser, hrange_bot, Subgroup.mem_map, Subgroup.mem_comap, Subgroup.mem_bot,
      inc_k, MonoidHom.comp_apply, Subgroup.coe_subtype]
    constructor
    · rintro ⟨x, hx1, rfl⟩
      have hx_next : x.1 ∈ Group.lowerCentralSeriesOne N₁ (k + 1) :=
        (QuotientGroup.eq_one_iff x).mp hx1
      exact ⟨x.1, hx_next, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, Group.lowerCentralSeriesOne_antitone N₁ (Nat.le_succ k) hx⟩, ?_, rfl⟩
      exact (QuotientGroup.eq_one_iff _).mpr hx
  have hG_next_le_W : ∀ j : ℕ, G_ser (k + 1) ≤ W j := fun j g hg ↦ by
    rcases hg with ⟨x, hx, rfl⟩
    refine ⟨⟨x, Group.lowerCentralSeriesOne_antitone N₁ (Nat.le_succ k) hx⟩, ?_, rfl⟩
    have h1 : πk ⟨x, Group.lowerCentralSeriesOne_antitone N₁ (Nat.le_succ k) hx⟩ = 1 :=
      (QuotientGroup.eq_one_iff _).mpr hx
    exact show πk _ ∈ (δ_hom j).range by rw [h1]; exact one_mem _
  have hθ_comm_δ : ∀ (z : ℤ) (u : L), δ ((θ ^ z) u) = (θ ^ z) (δ u) := by
    intro z u
    change θ ((θ ^ z) u) * ((θ ^ z) u)⁻¹ = (θ ^ z) (θ u * u⁻¹)
    rw [map_mul, map_inv]
    have hcomm : θ ((θ ^ z) u) = (θ ^ z) (θ u) := by
      change (θ * θ ^ z) u = (θ ^ z * θ) u
      rw [← zpow_one_add, ← zpow_add_one, add_comm (1 : ℤ) z]
    rw [hcomm]
  have hθ_pres_range : ∀ (j : ℕ) (z : ℤ) (u : L),
      u ∈ (δ_hom j).range → (θ ^ z) u ∈ (δ_hom j).range := by
    intro j z u ⟨v, hv⟩
    refine ⟨(θ ^ z) v, ?_⟩
    rw [hδ_hom_apply] at hv ⊢
    have hit : ∀ (l : ℕ) (w : L), δ^[l] ((θ ^ z) w) = (θ ^ z) (δ^[l] w) := fun l ↦ by
      induction l with
      | zero => intro w; rfl
      | succ l ihl =>
        intro w; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ihl, hθ_comm_δ]
    rw [hit, hv]
  have hθ_zpow_step : ∀ (j : ℕ) (z : ℤ) (u : L),
      u ∈ (δ_hom j).range → (θ ^ z) u * u⁻¹ ∈ (δ_hom (j + 1)).range := by
    intro j z
    have hnat : ∀ (m_e : ℕ) (u : L),
        u ∈ (δ_hom j).range → (θ ^ m_e) u * u⁻¹ ∈ (δ_hom (j + 1)).range := by
      intro m_e
      induction m_e with
      | zero => intro u _; simp
      | succ m_e ihm =>
        intro u hu
        have h1 : (θ ^ (m_e + 1)) u * u⁻¹ =
            δ ((θ ^ m_e) u) * ((θ ^ m_e) u * u⁻¹) := by
          have hpow : θ ((θ ^ m_e) u) = (θ ^ (m_e + 1)) u := by
            change (θ * θ ^ m_e) u = (θ ^ (m_e + 1)) u; rw [pow_succ']
          change _ = (θ ((θ ^ m_e) u) * ((θ ^ m_e) u)⁻¹) * ((θ ^ m_e) u * u⁻¹)
          rw [hpow]; group
        rw [h1]
        have hmem1 : δ ((θ ^ m_e) u) ∈ (δ_hom (j + 1)).range := by
          have hshift : (θ ^ m_e) u ∈ (δ_hom j).range := by
            simpa [zpow_natCast] using hθ_pres_range j (m_e : ℤ) u hu
          rcases hshift with ⟨v, hv⟩
          exact ⟨v, by change δ (δ_hom j v) = _; rw [hv]⟩
        exact mul_mem hmem1 (ihm u hu)
    cases z with
    | ofNat m_e =>
      intro u hu; simpa [Int.ofNat_eq_natCast, zpow_natCast] using hnat m_e u hu
    | negSucc m_e =>
      intro u hu
      let u' : L := (θ ^ Int.negSucc m_e) u
      have hu' : u' ∈ (δ_hom j).range := hθ_pres_range j (Int.negSucc m_e) u hu
      have heq : (θ ^ Int.negSucc m_e) u * u⁻¹ = ((θ ^ (m_e + 1)) u' * u'⁻¹)⁻¹ := by
        have hcancel : (θ ^ (m_e + 1)) u' = u := by
          dsimp only [u']
          change ((θ ^ ((m_e + 1 : ℕ) : ℤ)) * (θ ^ Int.negSucc m_e)) u = u
          rw [← zpow_add, show ((m_e + 1 : ℕ) : ℤ) + Int.negSucc m_e = 0 by omega, zpow_zero]
          rfl
        change u' * u⁻¹ = ((θ ^ (m_e + 1)) u' * u'⁻¹)⁻¹
        rw [hcancel]; group
      rw [heq]
      exact inv_mem (hnat (m_e + 1) u' hu')
  have hW_comm : ∀ j : ℕ, ⁅W j, (⊤ : Subgroup Γ₂)⁆ ≤ W (j + 1) := by
    intro j
    rw [Subgroup.commutator_le]
    intro x hx g _
    rcases hx with ⟨a, ha_mem, rfl⟩
    obtain ⟨n₀, z, rfl⟩ := hΓ₂_decomp g
    have hcomm_split : ⁅inc_k a, ι n₀ * t₂ ^ z⁆ =
        ⁅inc_k a, ι n₀⁆ * (⁅ι n₀, ⁅inc_k a, t₂ ^ z⁆⁆ * ⁅inc_k a, t₂ ^ z⁆) := by
      simp only [commutatorElement_def]; group
    rw [hcomm_split]
    have h1 : ⁅inc_k a, ι n₀⁆ ∈ G_ser (k + 1) := by
      refine ⟨⁅a.1, n₀⁆, ?_, ?_⟩
      · rw [Group.lowerCentralSeriesOne_succ_eq_commutator N₁ hk]
        exact Subgroup.commutator_mem_commutator a.2 (Subgroup.mem_top n₀)
      · simp [inc_k, commutatorElement_def, map_mul, map_inv]
    have htz_in_k : ∃ b : ↥(Group.lowerCentralSeriesOne N₁ k),
        inc_k b = ⁅inc_k a, t₂ ^ z⁆ ∧ πk b ∈ (δ_hom (j + 1)).range := by
      let b_elem : ↥(Group.lowerCentralSeriesOne N₁ k) :=
        a * (PaperLib.Group.lowerCentralSubgroupEquiv τ k ^ ((Q : ℤ) * z)) a⁻¹
      have hτk_zpow : ∀ (e_z : ℤ) (y : ↥(Group.lowerCentralSeriesOne N₁ k)),
          (((PaperLib.Group.lowerCentralSubgroupEquiv τ k ^ e_z) y).1 : Γ₁) =
            t₁ ^ e_z * y.1.1 * (t₁ ^ e_z)⁻¹ := by
        intro e_z
        have hpos : ∀ (m_e : ℕ) (y : ↥(Group.lowerCentralSeriesOne N₁ k)),
            (((PaperLib.Group.lowerCentralSubgroupEquiv τ k ^ m_e) y).1 : Γ₁) =
              t₁ ^ m_e * y.1.1 * (t₁ ^ m_e)⁻¹ := by
          intro m_e
          induction m_e with
          | zero => intro y; simp
          | succ m_e ihm =>
            intro y
            rw [pow_succ']
            change ((PaperLib.Group.lowerCentralSubgroupEquiv τ k
              ((PaperLib.Group.lowerCentralSubgroupEquiv τ k ^ m_e) y)).1 : Γ₁) = _
            change t₁ * ((PaperLib.Group.lowerCentralSubgroupEquiv τ k ^ m_e) y).1.1 * t₁⁻¹ = _
            rw [ihm, pow_succ', mul_inv_rev]; group
        cases e_z with
        | ofNat m_e =>
          intro y; simpa [Int.ofNat_eq_natCast, zpow_natCast] using hpos m_e y
        | negSucc m_e =>
          intro y
          have hinv_eq : (PaperLib.Group.lowerCentralSubgroupEquiv τ k ^ (m_e + 1))
              ((PaperLib.Group.lowerCentralSubgroupEquiv τ k ^ Int.negSucc m_e) y) = y := by
            change ((PaperLib.Group.lowerCentralSubgroupEquiv τ k ^ ((m_e + 1 : ℕ) : ℤ)) *
              (PaperLib.Group.lowerCentralSubgroupEquiv τ k ^ Int.negSucc m_e)) y = y
            rw [← zpow_add, show ((m_e + 1 : ℕ) : ℤ) + Int.negSucc m_e = 0 by omega, zpow_zero]
            rfl
          have hval := hpos (m_e + 1)
            ((PaperLib.Group.lowerCentralSubgroupEquiv τ k ^ Int.negSucc m_e) y)
          rw [hinv_eq] at hval
          rw [zpow_negSucc t₁ m_e]
          calc ((PaperLib.Group.lowerCentralSubgroupEquiv τ k ^ Int.negSucc m_e) y).1.1
              = (t₁ ^ (m_e + 1))⁻¹ * (t₁ ^ (m_e + 1) *
                  ((PaperLib.Group.lowerCentralSubgroupEquiv τ k ^ Int.negSucc m_e) y).1.1 *
                  (t₁ ^ (m_e + 1))⁻¹) * t₁ ^ (m_e + 1) := by group
            _ = (t₁ ^ (m_e + 1))⁻¹ * y.1.1 * ((t₁ ^ (m_e + 1))⁻¹)⁻¹ := by
                rw [← hval, inv_inv]
      have hinc_b : inc_k b_elem = ⁅inc_k a, t₂ ^ z⁆ := by
        apply Subtype.ext
        change a.1.1 *
            ((PaperLib.Group.lowerCentralSubgroupEquiv τ k ^ ((Q : ℤ) * z)) a⁻¹).1.1 =
          (a.1.1 * (t₀ ^ z) * a.1.1⁻¹ * (t₀ ^ z)⁻¹)
        rw [hτk_zpow, zpow_mul, zpow_natCast]
        dsimp only [t₀]
        change a.1.1 * ((t₁ ^ Q) ^ z * a.1.1⁻¹ * ((t₁ ^ Q) ^ z)⁻¹) = _
        group
      have hπ_b : πk b_elem = ((θ ^ z) (πk a) * (πk a)⁻¹)⁻¹ := by
        have hmap_zpow : ∀ (e_z : ℤ) (y : ↥(Group.lowerCentralSeriesOne N₁ k)),
            πk ((PaperLib.Group.lowerCentralSubgroupEquiv τ k ^ e_z) y) = (α ^ e_z) (πk y) := by
          intro e_z
          have hpos : ∀ (m_e : ℕ) (y : ↥(Group.lowerCentralSeriesOne N₁ k)),
              πk ((PaperLib.Group.lowerCentralSubgroupEquiv τ k ^ m_e) y) = (α ^ m_e) (πk y) := by
            intro m_e
            induction m_e with
            | zero => intro y; rfl
            | succ m_e ihm =>
              intro y
              rw [pow_succ', pow_succ']
              change πk (PaperLib.Group.lowerCentralSubgroupEquiv τ k
                ((PaperLib.Group.lowerCentralSubgroupEquiv τ k ^ m_e) y)) = α ((α ^ m_e) (πk y))
              rw [← ihm y]
              exact (PaperLib.Group.LowerCentralFactor.mapEquiv_mk τ k _).symm
          cases e_z with
          | ofNat m_e =>
            intro y; simpa [Int.ofNat_eq_natCast, zpow_natCast] using hpos m_e y
          | negSucc m_e =>
            intro y
            apply (α ^ (m_e + 1)).injective
            rw [← hpos (m_e + 1)]
            have hL1 : (PaperLib.Group.lowerCentralSubgroupEquiv τ k ^ (m_e + 1))
                ((PaperLib.Group.lowerCentralSubgroupEquiv τ k ^ Int.negSucc m_e) y) = y := by
              change ((PaperLib.Group.lowerCentralSubgroupEquiv τ k ^ ((m_e + 1 : ℕ) : ℤ)) *
                (PaperLib.Group.lowerCentralSubgroupEquiv τ k ^ Int.negSucc m_e)) y = y
              rw [← zpow_add, show ((m_e + 1 : ℕ) : ℤ) + Int.negSucc m_e = 0 by omega, zpow_zero]
              rfl
            have hR1 : (α ^ (m_e + 1)) ((α ^ Int.negSucc m_e) (πk y)) = πk y := by
              change ((α ^ ((m_e + 1 : ℕ) : ℤ)) * (α ^ Int.negSucc m_e)) (πk y) = πk y
              rw [← zpow_add, show ((m_e + 1 : ℕ) : ℤ) + Int.negSucc m_e = 0 by omega, zpow_zero]
              rfl
            rw [hL1, hR1]
        dsimp only [b_elem]
        rw [map_mul, hmap_zpow, map_inv, map_inv]
        have hαQ : α ^ ((Q : ℤ) * z) = θ ^ z := by
          dsimp only [θ]; rw [zpow_mul, zpow_natCast]
        rw [hαQ, mul_inv, inv_inv, mul_comm]
      refine ⟨b_elem, hinc_b, ?_⟩
      rw [hπ_b]
      exact inv_mem (hθ_zpow_step j z (πk a) ha_mem)
    obtain ⟨b, hb_eq, hb_mem⟩ := htz_in_k
    have h2 : ⁅ι n₀, ⁅inc_k a, t₂ ^ z⁆⁆ ∈ G_ser (k + 1) := by
      rw [← hb_eq]
      refine ⟨⁅n₀, b.1⁆, ?_, ?_⟩
      · exact PaperLib.Group.comm_mem_lowerCentralSeriesOne_succ n₀ b.2
      · simp [inc_k, commutatorElement_def, map_mul, map_inv]
    have h3 : ⁅inc_k a, t₂ ^ z⁆ ∈ W (j + 1) := ⟨b, hb_mem, hb_eq⟩
    exact mul_mem (hG_next_le_W (j + 1) h1) (mul_mem (hG_next_le_W (j + 1) h2) h3)
  have hW_ind : ∀ j : ℕ, Group.lowerCentralSeriesOne Γ₂ (n + j) ≤ W j := by
    intro j
    induction j with
    | zero => simpa [hW_zero] using hle_k
    | succ j ih =>
      rw [← add_assoc, Group.lowerCentralSeriesOne_succ_eq_commutator Γ₂ (by omega)]
      exact (Subgroup.commutator_mono ih le_rfl).trans (hW_comm j)
  refine ⟨n + (r_k + 1), by omega, (hW_ind (r_k + 1)).trans hW_end.le⟩

/-- **Main semidirect-extension nilpotency theorem**: if `Γ` has weakly polynomial growth, `N ◁ Γ`
is finitely generated and virtually nilpotent, and `ψ : Γ →* Multiplicative ℤ` is surjective with
kernel `N`, then `Γ` is virtually nilpotent. -/
theorem isVirtuallyNilpotent_of_normal_virtuallyNilpotent_cyclicQuotient
    {Γ : Type*} [Group Γ] {S : Set Γ}
    (hS : Group.IsFiniteSymmGenSet S) (hweak : Group.HasWeaklyPolynomialGrowthSet S)
    (N : Subgroup Γ) [hN : N.Normal] (hN_fg : Group.FG N)
    (hN_vn : Group.IsVirtuallyNilpotent N)
    (ψ : Γ →* Multiplicative ℤ) (hψ_surj : Function.Surjective ψ)
    (hψ_ker : ψ.ker = N) :
    Group.IsVirtuallyNilpotent Γ := by
  classical
  -- Step 1: Characteristic finite-index nilpotent subgroup `N₀ ≤ N`, normal in `Γ`.
  obtain ⟨N₀, c, hN₀_le, hN₀_norm, hN₀_fi, hN₀_step⟩ :=
    exists_char_nilpotent_finiteIndex N hN_fg hN_vn
  -- Step 2: Finite-index subgroup `Γ₁ = N₀ ⊔ zpowers t` with weakly polynomial growth.
  obtain ⟨t, ht⟩ := hψ_surj (Multiplicative.ofAdd 1)
  let Γ₁ : Subgroup Γ := N₀ ⊔ Subgroup.zpowers t
  have hΓ₁_fi : Γ₁.FiniteIndex := by
    have : Finite (N ⧸ N₀.subgroupOf N) := Subgroup.finite_quotient_of_finiteIndex
    let surj : N ⧸ N₀.subgroupOf N → Γ ⧸ Γ₁ :=
      Quotient.lift (fun n : N ↦ QuotientGroup.mk n.1) fun a b hab ↦ by
        have hmem : a⁻¹ * b ∈ N₀.subgroupOf N := QuotientGroup.leftRel_apply.mp hab
        exact QuotientGroup.eq.mpr (Subgroup.mem_sup_left hmem)
    have hsurj : Function.Surjective surj := fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      let z : ℤ := Multiplicative.toAdd (ψ g)
      have hn : g * (t ^ z)⁻¹ ∈ N := by
        rw [← hψ_ker, MonoidHom.mem_ker, map_mul, map_inv, map_zpow, ht]
        change ψ g * (Multiplicative.ofAdd (z • (1 : ℤ)))⁻¹ = 1
        simp [z]
      refine ⟨QuotientGroup.mk ⟨g * (t ^ z)⁻¹, hn⟩, ?_⟩
      apply QuotientGroup.eq.mpr
      have hcalc : (g * (t ^ z)⁻¹)⁻¹ * g = t ^ z := by group
      rw [hcalc]
      exact Subgroup.mem_sup_right ⟨z, rfl⟩
    have : Finite (Γ ⧸ Γ₁) := Finite.of_surjective surj hsurj
    exact Subgroup.finiteIndex_of_finite_quotient
  obtain ⟨S₁, hS₁, hweak₁⟩ := SimpleGraph.exists_weaklyPolynomial_of_finiteIndex hS hweak Γ₁
  let N₁ : Subgroup Γ₁ := N₀.subgroupOf Γ₁
  have hN₁_norm : N₁.Normal := hN₀_norm.subgroupOf Γ₁
  let t₁ : Γ₁ := ⟨t, Subgroup.mem_sup_right (Subgroup.mem_zpowers t)⟩
  have hN₁_equiv : N₀ ≃* N₁ :=
    { toFun := fun x ↦ ⟨⟨x.1, Subgroup.mem_sup_left x.2⟩, x.2⟩
      invFun := fun y ↦ ⟨y.1.1, y.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
      map_mul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl) }
  have hN₁_step : Group.IsNilpotentOfStep N₁ c :=
    (Group.isNilpotentOfStep_congr hN₁_equiv).mp hN₀_step
  have hN₁_fg : Group.FG N₁ := by
    have hsub_fg : Group.FG (N₀.subgroupOf N) := Subgroup.fg_of_index_ne_zero (N₀.subgroupOf N)
    let e_sub : N₀.subgroupOf N ≃* N₁ :=
      { toFun := fun x ↦ ⟨⟨x.1.1, Subgroup.mem_sup_left x.2⟩, x.2⟩
        invFun := fun y ↦ ⟨⟨y.1.1, hN₀_le y.2⟩, y.2⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        map_mul' := fun _ _ ↦ Subtype.ext (Subtype.ext rfl) }
    exact Group.fg_of_surjective (f := e_sub.toMonoidHom) e_sub.surjective
  have hΓ₁_decomp : ∀ g : Γ₁, ∃ (n : N₁) (z : ℤ), g = n.1 * t₁ ^ z := fun g ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := mem_sup_of_normal g.2
    rcases hb with ⟨z, rfl⟩
    refine ⟨⟨⟨a, Subgroup.mem_sup_left ha⟩, ha⟩, z, Subtype.ext ?_⟩
    simpa [t₁] using hab
  -- Step 3: Common unipotent exponent `Q ≥ 1` across `1 ≤ k ≤ c`.
  have hfactor_unip := fun k (hk : 1 ≤ k) ↦
    exists_unipotent_pow_on_lowerCentralFactor hS₁ hweak₁ N₁ hN₁_fg t₁ k hk
  choose q_fac r_fac hq_pos hδ_nil using hfactor_unip
  let Q : ℕ := ∏ k ∈ Finset.Icc 1 c, if hk : 1 ≤ k then q_fac k hk else 1
  have hQ_pos : 0 < Q := by
    refine Finset.prod_pos fun k _ ↦ ?_
    by_cases hk : 1 ≤ k
    · simp only [hk, ↓reduceDIte]; exact hq_pos k hk
    · simp only [hk, ↓reduceDIte]; exact Nat.one_pos
  -- Step 4: Finite-index subgroup `Γ₂ = N₁ ⊔ zpowers (t₁ ^ Q)` is nilpotent.
  let t₀ : Γ₁ := t₁ ^ Q
  let Γ₂ : Subgroup Γ₁ := N₁ ⊔ Subgroup.zpowers t₀
  have hΓ₂_fi : Γ₂.FiniteIndex := by
    let surj : Fin Q → Γ₁ ⧸ Γ₂ := fun i ↦ QuotientGroup.mk (t₁ ^ (i : ℕ))
    have hsurj : Function.Surjective surj := fun q ↦ by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨n, z, rfl⟩ := hΓ₁_decomp g
      let rem : ℤ := z % (Q : ℤ)
      have hQ_int : (0 : ℤ) < (Q : ℤ) := Int.natCast_pos.mpr hQ_pos
      have hrem_nn : 0 ≤ rem := Int.emod_nonneg z hQ_int.ne'
      have hrem_lt : rem < (Q : ℤ) := Int.emod_lt_of_pos z hQ_int
      let idx : Fin Q := ⟨rem.toNat, by omega⟩
      refine ⟨idx, ?_⟩
      apply QuotientGroup.eq.mpr
      have hrem_eq : ((idx : ℕ) : ℤ) = rem := Int.toNat_of_nonneg hrem_nn
      have hdiv_eq : z = (Q : ℤ) * (z / (Q : ℤ)) + ((idx : ℕ) : ℤ) := by
        rw [hrem_eq]; exact (Int.mul_ediv_add_emod z (Q : ℤ)).symm
      have hconj_n : (t₁ ^ (idx : ℕ))⁻¹ * n.1 * t₁ ^ (idx : ℕ) ∈ N₁ := by
        simpa [inv_inv] using hN₁_norm.conj_mem n.1 n.2 (t₁ ^ (idx : ℕ))⁻¹
      have hcalc : (t₁ ^ (idx : ℕ))⁻¹ * (n.1 * t₁ ^ z) =
          ((t₁ ^ (idx : ℕ))⁻¹ * n.1 * t₁ ^ (idx : ℕ)) * t₀ ^ (z / (Q : ℤ)) := by
        conv_lhs => rw [hdiv_eq, zpow_add, zpow_mul, zpow_natCast, zpow_natCast]
        dsimp only [t₀]
        have hcomm_t : t₁ ^ (idx : ℕ) * (t₁ ^ Q) ^ (z / (Q : ℤ)) =
            (t₁ ^ Q) ^ (z / (Q : ℤ)) * t₁ ^ (idx : ℕ) := by
          rw [← zpow_natCast t₁ Q, ← zpow_mul, ← zpow_natCast t₁ (idx : ℕ), ← zpow_add,
            ← zpow_add, add_comm]
        calc (t₁ ^ (idx : ℕ))⁻¹ * (n.1 * ((t₁ ^ Q) ^ (z / (Q : ℤ)) * t₁ ^ (idx : ℕ)))
            = (t₁ ^ (idx : ℕ))⁻¹ * (n.1 * (t₁ ^ (idx : ℕ) * (t₁ ^ Q) ^ (z / (Q : ℤ)))) := by
              rw [hcomm_t]
          _ = ((t₁ ^ (idx : ℕ))⁻¹ * n.1 * t₁ ^ (idx : ℕ)) * (t₁ ^ Q) ^ (z / (Q : ℤ)) := by
              group
      rw [hcalc]
      exact mul_mem (Subgroup.mem_sup_left hconj_n) (Subgroup.mem_sup_right ⟨z / (Q : ℤ), rfl⟩)
    have : Finite (Γ₁ ⧸ Γ₂) := Finite.of_surjective surj hsurj
    exact Subgroup.finiteIndex_of_finite_quotient
  let ι : N₁ →* Γ₂ := inclNormalSup N₁ t₀
  let t₂ : Γ₂ := ⟨t₀, Subgroup.mem_sup_right (Subgroup.mem_zpowers t₀)⟩
  have hΓ₂_decomp : ∀ g : Γ₂, ∃ (n : N₁) (z : ℤ), g = ι n * t₂ ^ z := fun g ↦ by
    obtain ⟨a, ha, b, hb, hab⟩ := mem_sup_of_normal g.2
    rcases hb with ⟨z, rfl⟩
    refine ⟨⟨a, ha⟩, z, Subtype.ext ?_⟩
    simpa [ι, inclNormalSup, t₂] using hab
  let G_ser : ℕ → Subgroup Γ₂ := fun k ↦ (Group.lowerCentralSeriesOne N₁ k).map ι
  have hG_one : G_ser 1 = ι.range := by
    have h1 : Group.lowerCentralSeriesOne N₁ 1 = ⊤ := rfl
    dsimp only [G_ser]
    rw [h1, ← MonoidHom.range_eq_map]
  have hG_bot : G_ser (c + 1) = ⊥ := by
    dsimp only [G_ser]
    rw [Group.isNilpotentOfStep_iff.mp hN₁_step, Subgroup.map_bot]
  have hG_step1 : Group.lowerCentralSeriesOne Γ₂ 2 ≤ G_ser 1 := by
    rw [hG_one, Group.lowerCentralSeriesOne_two_eq_commutator, commutator_def,
      Subgroup.commutator_le]
    intro a _ b _
    obtain ⟨n₁, z₁, rfl⟩ := hΓ₂_decomp a
    obtain ⟨n₂, z₂, rfl⟩ := hΓ₂_decomp b
    have hmem_N₁ : (⁅ι n₁ * t₂ ^ z₁, ι n₂ * t₂ ^ z₂⁆ : Γ₂).1 ∈ N₁ := by
      have hψ1 : ψ (Γ₁.subtype (⁅ι n₁ * t₂ ^ z₁, ι n₂ * t₂ ^ z₂⁆ : Γ₂).1) = 1 := by
        let φ := ψ.comp (Γ₁.subtype.comp Γ₂.subtype)
        change φ ⁅ι n₁ * t₂ ^ z₁, ι n₂ * t₂ ^ z₂⁆ = 1
        apply Multiplicative.toAdd.injective
        simp only [commutatorElement_def, map_mul, map_inv, toAdd_mul, toAdd_inv, toAdd_one]
        ring
      obtain ⟨n₀, z₀, hdec⟩ := hΓ₂_decomp ⁅ι n₁ * t₂ ^ z₁, ι n₂ * t₂ ^ z₂⁆
      have hz0 : z₀ = 0 := by
        have hψ0 : ψ (Γ₁.subtype (ι n₀ * t₂ ^ z₀).1) = 1 := by
          rw [← hdec]; exact hψ1
        have hn0_ker : ψ ((ι n₀).1.1) = 1 :=
          MonoidHom.mem_ker.mp (hψ_ker.symm ▸ hN₀_le n₀.2)
        have ht0 : ψ (t ^ ((Q : ℤ) * z₀)) = 1 := by
          have h1 : ψ ((ι n₀).1.1 * (t ^ Q) ^ z₀) = 1 := hψ0
          rw [map_mul, hn0_ker, one_mul, ← zpow_natCast t Q, ← zpow_mul] at h1
          exact h1
        rw [map_zpow, ht] at ht0
        have hadd : ((Q : ℤ) * z₀) = 0 := by
          simpa using congrArg Multiplicative.toAdd ht0
        exact (mul_eq_zero.mp hadd).resolve_left (Int.natCast_ne_zero.mpr hQ_pos.ne')
      rw [hdec, hz0, zpow_zero, mul_one]
      exact n₀.2
    exact ⟨⟨_, hmem_N₁⟩, Subtype.ext rfl⟩
  have hreach : ∀ k : ℕ, 1 ≤ k → k ≤ c + 1 →
      ∃ n : ℕ, 1 ≤ n ∧ Group.lowerCentralSeriesOne Γ₂ n ≤ G_ser k := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      intro _ hkc
      by_cases hk0 : k = 0
      · subst hk0; exact ⟨2, by omega, hG_step1⟩
      · have hk1 : 1 ≤ k := by omega
        obtain ⟨n, hn, hle⟩ := ih hk1 (by omega)
        have hdvd_Q : q_fac k hk1 ∣ Q := by
          have h1 := Finset.dvd_prod_of_mem (s := Finset.Icc 1 c)
            (fun j ↦ if hj : 1 ≤ j then q_fac j hj else 1) (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
          simpa only [hk1, ↓reduceDIte] using h1
        exact lowerCentralSeriesOne_drop_of_unipotent_factor N₁ t₁ Q k hk1
          (q_fac k hk1) (r_fac k hk1) hdvd_Q (hδ_nil k hk1) n hn hle
  obtain ⟨n_end, hn_end, hle_bot⟩ := hreach (c + 1) (by omega) le_rfl
  rw [hG_bot] at hle_bot
  have hΓ₂_step : Group.IsNilpotentOfStep Γ₂ (n_end - 1) := by
    rw [Group.isNilpotentOfStep_iff, Nat.sub_add_cancel hn_end]
    exact eq_bot_iff.mpr hle_bot
  have hΓ₂_vn : Group.IsVirtuallyNilpotent Γ₂ :=
    (Group.isVirtuallyNilpotent_iff_exists_isNilpotentOfStep Γ₂).mpr
      ⟨⊤, n_end - 1, inferInstance,
        (Group.isNilpotentOfStep_congr Subgroup.topEquiv).mpr hΓ₂_step⟩
  have hΓ₁_vn : Group.IsVirtuallyNilpotent Γ₁ :=
    Group.isVirtuallyNilpotent_of_finiteIndex_subgroup Γ₂ hΓ₂_vn
  exact Group.isVirtuallyNilpotent_of_finiteIndex_subgroup Γ₁ hΓ₁_vn

end SemidirectCyclicNilpotent
