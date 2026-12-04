module

public import PaperLib.GroupTheory.FiniteSimpleGroup.DiagonalAction

/-!
# Product-Action and Wreath Realizations for O'Nan–Scott Cases

This module establishes the three wreath-product / product-action realization theorems needed to
assemble the pure-proof under standard Lean axioms of the Liebeck–Praeger–Saxl O'Nan–Scott theorem
in `ONanScott`:

1. Shared full-diagonal helpers (`exists_fullDiagonal_forall_of_basepoint`,
   `natCard_eq_pow_sub_one_of_fullDiagonal`) transporting a full-diagonal socle stabilizer across
   all points of $\Omega$ and computing $|\Omega| = |T|^{k - 1}$.
2. Holomorph-compound realization (`exists_holomorphCompound_wreath`) for two distinct minimal
   normal subgroups $M \neq N$ with $M \simeq^* T^m$ ($m \ge 2$).
3. Product-action realization (`exists_productAction_wreath`) for a unique minimal normal socle
   $\mathrm{Soc}(G) \simeq^* T^k$ ($k \ge 2$) whose stabilizer projects onto a proper nontrivial
   subgroup $1 < R_0 < T$.
4. Compound-diagonal realization (`exists_compoundDiagonal_wreath`) for a unique minimal normal
   socle $\mathrm{Soc}(G) \simeq^* T^k$ ($k \ge 2$) with a proper nontrivial $G$-invariant diagonal
   partition on $\mathrm{Fin}(k)$.

## Main declarations

- `MulAction.exists_fullDiagonal_forall_of_basepoint`
- `MulAction.natCard_eq_pow_sub_one_of_fullDiagonal`
- `MulAction.exists_holomorphCompound_wreath`
- `MulAction.exists_productAction_wreath`
- `MulAction.exists_compoundDiagonal_wreath`
-/

@[expose] public section

namespace MulAction

/-! ### 1. Full-diagonal transport and cardinality helpers -/

section FullDiagonalHelpers

/-- If $\mathrm{Soc}(G) \simeq^* (\mathrm{Fin}(k) \to T)$ acts transitively on $\Omega$ and the
basepoint stabilizer $\mathrm{Soc}(G)_{\omega_0}$ is a full diagonal subgroup, then every point
stabilizer $\mathrm{Soc}(G)_\omega$ is a full diagonal subgroup. -/
theorem exists_fullDiagonal_forall_of_basepoint {G Ω T : Type*} [Group G] [MulAction G Ω]
    [Group T] {k : ℕ} (e : Subgroup.socle G ≃* (Fin k → T))
    (hTr : IsPretransitive (Subgroup.socle G) Ω) (ω₀ : Ω) (α₀ : Fin k → MulAut T)
    (hdiag₀ : ∀ b : Subgroup.socle G,
      b.1 ∈ stabilizer G ω₀ ↔ ∃ t : T, ∀ i : Fin k, e b i = α₀ i t) :
    ∀ ω : Ω, ∃ α : Fin k → MulAut T, ∀ b : Subgroup.socle G,
      b.1 ∈ stabilizer G ω ↔ ∃ t : T, ∀ i : Fin k, e b i = α i t := by
  intro ω
  obtain ⟨c, rfl⟩ := @exists_smul_eq _ _ _ hTr ω₀ ω
  refine ⟨fun i ↦ (α₀ i).trans (MulAut.conj (e c i)), fun b ↦ ?_⟩
  let b' : Subgroup.socle G := c⁻¹ * b * c
  have hstab_iff : b.1 ∈ stabilizer G (c.1 • ω₀) ↔ b'.1 ∈ stabilizer G ω₀ := by
    rw [mem_stabilizer_iff, mem_stabilizer_iff]
    change b.1 • (c.1 • ω₀) = c.1 • ω₀ ↔ (c.1⁻¹ * b.1 * c.1) • ω₀ = ω₀
    rw [mul_smul, mul_smul, inv_smul_eq_iff]
  change b.1 ∈ stabilizer G (c.1 • ω₀) ↔ _
  rw [hstab_iff, hdiag₀ b']
  refine exists_congr fun t ↦ forall_congr' fun i ↦ ?_
  have he : e b' i = (e c i)⁻¹ * e b i * e c i := by
    simp [b', map_mul, map_inv]
  rw [he, MulEquiv.trans_apply, MulAut.conj_apply]
  constructor
  · intro h
    calc e b i = e c i * ((e c i)⁻¹ * e b i * e c i) * (e c i)⁻¹ := by group
      _ = e c i * α₀ i t * (e c i)⁻¹ := by rw [h]
  · intro h
    rw [h]; group

/-- If finite $\mathrm{Soc}(G) \simeq^* (\mathrm{Fin}(k) \to T)$ ($k \ge 1$) acts transitively on
finite $\Omega$ with full-diagonal basepoint stabilizer, then $|\Omega| = |T|^{k - 1}$. -/
theorem natCard_eq_pow_sub_one_of_fullDiagonal {G Ω T : Type*} [Group G]
    [MulAction G Ω] [Group T] [Finite T] {k : ℕ} (hk : 1 ≤ k)
    (e : Subgroup.socle G ≃* (Fin k → T)) (hTr : IsPretransitive (Subgroup.socle G) Ω)
    (ω₀ : Ω) (α₀ : Fin k → MulAut T)
    (hdiag₀ : ∀ b : Subgroup.socle G,
      b.1 ∈ stabilizer G ω₀ ↔ ∃ t : T, ∀ i : Fin k, e b i = α₀ i t) :
    Nat.card Ω = Nat.card T ^ (k - 1) := by
  have hcardΩ : (stabilizer (Subgroup.socle G) ω₀).index = Nat.card Ω := by
    rw [index_stabilizer, orbit_eq_univ, Set.ncard_univ]
  let i₀ : Fin k := ⟨0, by omega⟩
  let eStab : T ≃* stabilizer (Subgroup.socle G) ω₀ :=
    { toFun := fun t ↦ ⟨e.symm (fun i ↦ α₀ i t), (hdiag₀ _).mpr ⟨t, fun i ↦ by simp⟩⟩
      invFun := fun b ↦ (α₀ i₀).symm (e b.1 i₀)
      left_inv := fun t ↦ by simp
      right_inv := fun b ↦ by
        obtain ⟨t, ht⟩ := (hdiag₀ b.1).mp b.2
        refine Subtype.ext (e.injective (funext fun i ↦ ?_))
        have h0 : (α₀ i₀).symm (e b.1 i₀) = t := by rw [ht i₀, MulEquiv.symm_apply_apply]
        simp [h0, ht i]
      map_mul' := fun t₁ t₂ ↦ Subtype.ext (e.injective (funext fun i ↦ by simp)) }
  have hcardS : Nat.card (stabilizer (Subgroup.socle G) ω₀) = Nat.card T :=
    (Nat.card_congr eStab.toEquiv).symm
  have hmul := Subgroup.index_mul_card (stabilizer (Subgroup.socle G) ω₀)
  rw [hcardΩ, hcardS, Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin] at hmul
  have hpow : Nat.card T ^ k = Nat.card T ^ (k - 1) * Nat.card T := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [hpow] at hmul
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul

private noncomputable def mulEquivRange {A B : Type*} [Group A] [Group B] (f : A →* B)
    (hf : Function.Injective f) : A ≃* f.range :=
  MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩

private lemma isMinimalNormal_of_normal_of_isSimpleGroup {G : Type*} [Group G]
    {M : Subgroup G} (hN : M.Normal) [hS : IsSimpleGroup M] :
    PaperLib.Subgroup.IsMinimalNormal M := by
  refine ⟨hN, fun hbot ↦ ?_, fun K hK hKle ↦ ?_⟩
  · have : Nontrivial M := hS.toNontrivial
    exact not_subsingleton M (by rw [hbot]; infer_instance)
  · have : (K.subgroupOf M).Normal := Subgroup.normal_subgroupOf
    rcases hS.eq_bot_or_eq_top_of_normal (K.subgroupOf M) with hbot | htop
    · refine Or.inl (eq_bot_iff.mpr fun x hx ↦ ?_)
      have hm : (⟨x, hKle hx⟩ : M) ∈ K.subgroupOf M := hx
      rw [hbot, Subgroup.mem_bot] at hm
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val hm)
    · refine Or.inr (le_antisymm hKle fun x hx ↦ ?_)
      have hm : (⟨x, hx⟩ : M) ∈ K.subgroupOf M := htop.symm ▸ Subgroup.mem_top _
      exact hm

private lemma isNonabelianSimple_of_mulEquiv {T₁ T₂ : Type*} [Group T₁] [Group T₂]
    [hT₁ : Group.IsNonabelianSimple T₁] (e : T₁ ≃* T₂) : Group.IsNonabelianSimple T₂ :=
  have : IsSimpleGroup T₂ := e.symm.isSimpleGroup
  ⟨fun hComm ↦ hT₁.not_isMulCommutative
    (.of_comm fun a b ↦ e.injective (by rw [map_mul, map_mul, mul_comm']))⟩

private lemma eq_top_of_coordFactor_le_finPi {T : Type*} [Group T] {ℓ : ℕ}
    {K : Subgroup (Fin ℓ → T)}
    (hle : ∀ j : Fin ℓ, (MonoidHom.mulSingle (fun _ : Fin ℓ ↦ T) j).range ≤ K) :
    K = ⊤ := by
  classical
  refine top_unique fun f _ ↦ ?_
  have hstep : ∀ s : Finset (Fin ℓ), (fun j ↦ if j ∈ s then f j else 1) ∈ K := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have : (fun _ : Fin ℓ ↦ (1 : T)) = 1 := rfl
      simp [this]
    | @insert a s ha ih =>
      have hmul : (fun j ↦ if j ∈ insert a s then f j else 1) =
          MonoidHom.mulSingle (fun _ : Fin ℓ ↦ T) a (f a) *
            (fun j ↦ if j ∈ s then f j else 1) := by
        funext j
        by_cases hj : j = a
        · subst hj; simp [ha]
        · simp [hj]
      rw [hmul]
      exact K.mul_mem (hle a ⟨f a, rfl⟩) ih
  simpa using hstep Finset.univ

end FullDiagonalHelpers

/-! ### 2. Holomorph-compound wreath realization -/

section HolomorphCompoundRealization

/-- For finite faithful primitive $(G, \Omega)$ with two distinct minimal normal subgroups
$M \neq N$ where $M \simeq^* T^m$ ($m \ge 2$, $T$ nonabelian simple), $(G, \Omega)$ embeds into a
wreath product $H \wr \mathrm{Sym}(m)$ over a primitive holomorph-simple component
$(H, \mathrm{Fin}(d))$ with $d = |T|$. -/
theorem exists_holomorphCompound_wreath {G Ω : Type*} [Group G] [Finite G] [MulAction G Ω]
    [FaithfulSMul G Ω] [Nontrivial Ω] [IsPreprimitive G Ω] {m : ℕ} (hm : 2 ≤ m)
    {T M N : Subgroup G} [Group.IsNonabelianSimple T]
    (hM : PaperLib.Subgroup.IsMinimalNormal M) (hN : PaperLib.Subgroup.IsMinimalNormal N)
    (hne : M ≠ N)
    (eM : M ≃* (Fin m → T)) :
    ∃ (d : ℕ) (H : Subgroup (Equiv.Perm (Fin d)))
      (G' : Subgroup (TauCeti.WreathProduct H (Fin m)))
      (eG : G ≃* G') (eΩ : Ω ≃ (Fin m → Fin d)) (M_H N_H : Subgroup H),
      2 ≤ d ∧ d = Nat.card T ∧ IsPreprimitive H (Fin d) ∧
      (∀ (g : G) (ω : Ω), eΩ (g • ω) = eG g • eΩ ω) ∧
      PaperLib.Subgroup.IsMinimalNormal M_H ∧ PaperLib.Subgroup.IsMinimalNormal N_H ∧ M_H ≠ N_H ∧
      Group.IsNonabelianSimple M_H ∧ Nonempty (M_H ≃* N_H) ∧
      IsRegular M_H (Fin d) ∧ IsRegular N_H (Fin d) ∧
      Nat.card (Fin d) = Nat.card M_H ∧ Subgroup.socle H = M_H ⊔ N_H ∧
      ∃ φ : (H ⧸ Subgroup.socle H) →* MulAut.OutAut M_H, Function.Injective φ := by
  have : M.Normal := hM.normal
  have : N.Normal := hN.normal
  have hRegM : IsRegular M Ω := isRegular_of_isMinimalNormal_of_ne (Ω := Ω) hM hN hne
  have hRegN : IsRegular N Ω := isRegular_of_isMinimalNormal_of_ne (Ω := Ω) hN hM hne.symm
  obtain ⟨ω₀⟩ : Nonempty Ω := inferInstance
  let θ : M ≃* N := minNormalMulEquiv hM hN hne ω₀
  let eN : N ≃* (Fin m → T) := θ.symm.trans eM
  have hθ_conj : ∀ p ∈ stabilizer G ω₀, ∀ b : M,
      (⟨p * (θ b).1 * p⁻¹, hN.normal.conj_mem _ (θ b).2 p⟩ : N) =
        θ ⟨p * b.1 * p⁻¹, hM.normal.conj_mem _ b.2 p⟩ := by
    intro p hp b
    apply (hRegN.orbitEquiv ω₀).injective
    change (p * (θ b).1 * p⁻¹) • ω₀ = (θ ⟨p * b.1 * p⁻¹, _⟩).1 • ω₀
    have hp' : p • ω₀ = ω₀ := hp
    have hpinv : p⁻¹ • ω₀ = ω₀ := inv_smul_eq_iff.mpr hp'.symm
    rw [minNormalMulEquiv_smul hM hN hne ω₀, mul_smul, mul_smul, hpinv,
      minNormalMulEquiv_smul hM hN hne ω₀, ← mul_smul]
    change (p * b.1⁻¹) • ω₀ = (p * b.1 * p⁻¹)⁻¹ • ω₀
    have hinv : (p * b.1 * p⁻¹)⁻¹ = p * b.1⁻¹ * p⁻¹ := by group
    rw [hinv, mul_smul, mul_smul, hpinv, ← mul_smul]
  have hcoord_eq : ∀ g : G, Subgroup.coordPermHom eN g = Subgroup.coordPermHom eM g := by
    intro g
    obtain ⟨m₀, hm₀⟩ := @exists_smul_eq _ _ _ hRegM.isPretransitive (g • ω₀) ω₀
    change m₀.1 • (g • ω₀) = ω₀ at hm₀
    let p : G := m₀.1 * g
    have hp : p ∈ stabilizer G ω₀ := by simpa [p, mem_stabilizer_iff, mul_smul] using hm₀
    have hg : g = m₀.1⁻¹ * p := by simp [p]
    have hM_m₀ : Subgroup.coordPermHom eM m₀.1⁻¹ = 1 :=
      Subgroup.coordPermHom_eq_one_of_mem eM (M.inv_mem m₀.2)
    have hN_m₀ : Subgroup.coordPermHom eN m₀.1⁻¹ = 1 := by
      have hconj1 : Subgroup.conjFinPiHom eN m₀.1⁻¹ = 1 := MulEquiv.ext fun f ↦ by
        obtain ⟨n, rfl⟩ := eN.surjective f
        rw [Subgroup.conjFinPiHom_apply]
        change eN ⟨m₀.1⁻¹ * n.1 * (m₀.1⁻¹)⁻¹, _⟩ = eN n
        congr 1
        refine Subtype.ext ?_
        have hcomm := Subgroup.mem_centralizer_iff.mp
          (hM.le_centralizer_of_ne hN hne n.2) m₀.1⁻¹ (M.inv_mem m₀.2)
        change m₀.1⁻¹ * n.1 * (m₀.1⁻¹)⁻¹ = n.1
        rw [hcomm, mul_inv_cancel_right]
      change MulAut.coordPermHom (Subgroup.conjFinPiHom eN m₀.1⁻¹) = 1
      rw [hconj1, map_one]
    have hconj_p : Subgroup.conjFinPiHom eN p = Subgroup.conjFinPiHom eM p :=
      MulEquiv.ext fun f ↦ by
        let b : M := eM.symm f
        have hfM : eM b = f := eM.apply_symm_apply f
        have hfN : eN (θ b) = f := by simp [eN, hfM]
        rw [← hfN, Subgroup.conjFinPiHom_apply, hθ_conj p hp b, hfN, ← hfM,
          Subgroup.conjFinPiHom_apply]
        simp [eN]
    have hp_eq : Subgroup.coordPermHom eN p = Subgroup.coordPermHom eM p :=
      congrArg MulAut.coordPermHom hconj_p
    calc Subgroup.coordPermHom eN g
        = Subgroup.coordPermHom eN (m₀.1⁻¹ * p) := by rw [hg]
      _ = Subgroup.coordPermHom eN m₀.1⁻¹ * Subgroup.coordPermHom eN p := map_mul _ _ _
      _ = Subgroup.coordPermHom eM m₀.1⁻¹ * Subgroup.coordPermHom eM p := by
            rw [hM_m₀, hN_m₀, hp_eq]
      _ = Subgroup.coordPermHom eM (m₀.1⁻¹ * p) := (map_mul _ _ _).symm
      _ = Subgroup.coordPermHom eM g := by rw [← hg]
  let eProd : M × N ≃* Subgroup.socle G := prodMulEquivSocle (Ω := Ω) hM hN hne
  let ePiProd : ((Fin m → T) × (Fin m → T)) ≃* (Fin m → T × T) :=
    { toFun := fun p i ↦ (p.1 i, p.2 i)
      invFun := fun f ↦ (fun i ↦ (f i).1, fun i ↦ (f i).2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let eSoc : Subgroup.socle G ≃* (Fin m → T × T) :=
    (eProd.symm.trans (eM.prodCongr eN)).trans ePiProd
  have heSoc_apply : ∀ (bM : M) (bN : N) (i : Fin m),
      eSoc (eProd (bM, bN)) i = (eM bM i, eN bN i) := fun bM bN i ↦ by
    simp only [eSoc, ePiProd, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]; rfl
  let π : G →* Equiv.Perm (Fin m) := Subgroup.coordPermHom eM
  have hπ_tr : IsPretransitive π.range (Fin m) := Subgroup.isPretransitive_coordPermHom_range eM hM
  have hπ_soc : ∀ b : Subgroup.socle G, π b.1 = 1 := fun b ↦ by
    obtain ⟨⟨bM, bN⟩, hb⟩ := eProd.surjective b
    have hval : b.1 = bM.1 * bN.1 := (congrArg Subtype.val hb).symm
    rw [hval, map_mul, Subgroup.coordPermHom_eq_one_of_mem eM bM.2, one_mul, ← hcoord_eq bN.1]
    exact Subgroup.coordPermHom_eq_one_of_mem eN bN.2
  let α : G → Fin m → MulAut (T × T) := fun g i ↦
    (Subgroup.coordConjAut eM g i).prodCongr (Subgroup.coordConjAut eN g i)
  have hconj : ∀ (g : G) (b : Subgroup.socle G) (i : Fin m),
      eSoc ⟨g * b.1 * g⁻¹, Subgroup.instNormalSocle.conj_mem b.1 b.2 g⟩ (π g i) =
        α g i (eSoc b i) := by
    intro g b i
    obtain ⟨⟨bM, bN⟩, rfl⟩ := eProd.surjective b
    have hsub : (⟨g * (eProd (bM, bN)).1 * g⁻¹,
        Subgroup.instNormalSocle.conj_mem _ (eProd (bM, bN)).2 g⟩ : Subgroup.socle G) =
        eProd (⟨g * bM.1 * g⁻¹, hM.normal.conj_mem bM.1 bM.2 g⟩,
          ⟨g * bN.1 * g⁻¹, hN.normal.conj_mem bN.1 bN.2 g⟩) := Subtype.ext (by
      change g * (bM.1 * bN.1) * g⁻¹ = (g * bM.1 * g⁻¹) * (g * bN.1 * g⁻¹)
      group)
    rw [hsub, heSoc_apply, heSoc_apply]
    refine Prod.ext (Subgroup.coordPermHom_conj_apply eM g bM i) ?_
    change eN ⟨g * bN.1 * g⁻¹, _⟩ (π g i) = Subgroup.coordConjAut eN g i (eN bN i)
    rw [← hcoord_eq g]
    exact Subgroup.coordPermHom_conj_apply eN g bN i
  let diagTT : Subgroup (T × T) :=
    { carrier := {p : T × T | p.1 = p.2}
      one_mem' := rfl
      mul_mem' := fun {a b} h₁ h₂ ↦ by
        change a.1 = a.2 at h₁; change b.1 = b.2 at h₂
        change a.1 * b.1 = a.2 * b.2; rw [h₁, h₂]
      inv_mem' := fun {x} h ↦ by
        change x.1 = x.2 at h; change x.1⁻¹ = x.2⁻¹; rw [h] }
  have hdiag_ne_top : diagTT ≠ ⊤ := fun htop ↦ by
    have : Nontrivial T := inferInstance
    obtain ⟨t, ht⟩ := exists_ne (1 : T)
    have hmem : (t, (1 : T)) ∈ diagTT := htop.symm ▸ Subgroup.mem_top _
    exact ht hmem
  have hstab : ∀ b : Subgroup.socle G,
      b.1 ∈ stabilizer G ω₀ ↔ ∀ i : Fin m, eSoc b i ∈ diagTT := by
    intro b
    obtain ⟨⟨bM, bN⟩, rfl⟩ := eProd.surjective b
    have h1 : (eProd (bM, bN)).1 ∈ stabilizer G ω₀ ↔ bN = θ bM := by
      rw [mem_stabilizer_iff]
      change (bM.1 * bN.1) • ω₀ = ω₀ ↔ bN = θ bM
      rw [mul_smul, ← eq_inv_smul_iff, ← minNormalMulEquiv_smul hM hN hne ω₀ bM]
      exact ⟨fun h ↦ (hRegN.orbitEquiv ω₀).injective h, fun h ↦ by rw [h]⟩
    rw [h1]
    constructor
    · rintro rfl i
      rw [heSoc_apply]
      change eM bM i = eN (θ bM) i
      simp [eN]
    · intro h
      apply θ.symm.injective
      apply eM.injective
      funext i
      rw [θ.symm_apply_apply]
      have hi := h i
      rw [heSoc_apply] at hi
      exact hi.symm
  have hSocTr : IsPretransitive (Subgroup.socle G) Ω :=
    ((isQuasiPreprimitive_iff_nontrivial_and_forall_normal_ne_bot G Ω).mp inferInstance).2
      (Subgroup.socle G) inferInstance (socle_ne_bot_of_isQuasiPreprimitive Ω)
  obtain ⟨d, H, G', eG, eΩ, φ₀, hd2, hd_card, hHprim, hinter, _, _, hker, _, hH_to_G, _⟩ :=
    exists_primitive_wreath_embedding ω₀ hSocTr hm eSoc π hπ_tr hπ_soc α hconj
      (fun _ ↦ diagTT) hdiag_ne_top hstab
  have hd_eq : d = Nat.card T := by
    let eDiag : T ≃* diagTT :=
      { toFun := fun t ↦ ⟨(t, t), rfl⟩
        invFun := fun p ↦ p.1.1
        left_inv := fun _ ↦ rfl
        right_inv := fun p ↦ Subtype.ext (Prod.ext rfl p.2)
        map_mul' := fun _ _ ↦ rfl }
    have hmul := Subgroup.index_mul_card diagTT
    rw [Subgroup.index_eq_card, ← hd_card, ← Nat.card_congr eDiag.toEquiv, Nat.card_prod] at hmul
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos hmul
  have hφ₀_inj : Function.Injective φ₀ := (MonoidHom.ker_eq_bot_iff φ₀).mp <|
    eq_bot_iff.mpr fun p hp ↦ by
      have hall := (hker p).mp hp
      have hp1 : p.1 = p.2 := by simpa [diagTT] using hall (1, 1)
      have hpZ : p.1 ∈ Subgroup.center T := Subgroup.mem_center_iff.mpr fun u ↦ by
        have hu : u⁻¹ * p.1 * u = p.2 := by simpa [diagTT] using hall (u, 1)
        have hu' : u⁻¹ * p.1 * u = p.1 := hu.trans hp1.symm
        calc u * p.1 = u * (u⁻¹ * p.1 * u) := by rw [hu']
          _ = p.1 * u := by group
      rw [Group.IsNonabelianSimple.center_eq_bot, Subgroup.mem_bot] at hpZ
      exact Prod.ext hpZ (hp1.symm.trans hpZ)
  let M_H : Subgroup H := (φ₀.comp (MonoidHom.inl T T)).range
  let N_H : Subgroup H := (φ₀.comp (MonoidHom.inr T T)).range
  let eMH : T ≃* M_H :=
    mulEquivRange (φ₀.comp (MonoidHom.inl T T)) (hφ₀_inj.comp fun _ _ h ↦ (Prod.mk.inj h).1)
  let eNH : T ≃* N_H :=
    mulEquivRange (φ₀.comp (MonoidHom.inr T T)) (hφ₀_inj.comp fun _ _ h ↦ (Prod.mk.inj h).2)
  have hMH_na : Group.IsNonabelianSimple M_H := isNonabelianSimple_of_mulEquiv eMH
  have hNH_na : Group.IsNonabelianSimple N_H := isNonabelianSimple_of_mulEquiv eNH
  have hMH_norm : M_H.Normal := ⟨by
    rintro _ ⟨t, rfl⟩ h
    obtain ⟨g, _, hg⟩ := hH_to_G h
    refine ⟨Subgroup.coordConjAut eM g ⟨0, by omega⟩ t, ?_⟩
    change φ₀ (Subgroup.coordConjAut eM g ⟨0, by omega⟩ t, 1) = h * φ₀ (t, 1) * h⁻¹
    rw [hg (t, 1)]
    exact congrArg φ₀ (Prod.ext rfl (map_one (Subgroup.coordConjAut eN g ⟨0, by omega⟩)).symm)⟩
  have hNH_norm : N_H.Normal := ⟨by
    rintro _ ⟨t, rfl⟩ h
    obtain ⟨g, _, hg⟩ := hH_to_G h
    refine ⟨Subgroup.coordConjAut eN g ⟨0, by omega⟩ t, ?_⟩
    change φ₀ (1, Subgroup.coordConjAut eN g ⟨0, by omega⟩ t) = h * φ₀ (1, t) * h⁻¹
    rw [hg (1, t)]
    exact congrArg φ₀ (Prod.ext (map_one (Subgroup.coordConjAut eM g ⟨0, by omega⟩)).symm rfl)⟩
  have hMH_min : PaperLib.Subgroup.IsMinimalNormal M_H :=
    isMinimalNormal_of_normal_of_isSimpleGroup hMH_norm
  have hNH_min : PaperLib.Subgroup.IsMinimalNormal N_H :=
    isMinimalNormal_of_normal_of_isSimpleGroup hNH_norm
  have hMH_ne : M_H ≠ N_H := fun hEq ↦ by
    have : Nontrivial T := inferInstance
    obtain ⟨t, ht⟩ := exists_ne (1 : T)
    have hmem : φ₀ (t, 1) ∈ N_H := hEq ▸ ⟨t, rfl⟩
    obtain ⟨u, hu⟩ := hmem
    exact ht (Prod.mk.inj (hφ₀_inj hu)).1.symm
  have : Nontrivial (Fin d) := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_fin]; omega)
  have hRegMH : IsRegular M_H (Fin d) :=
    isRegular_of_isMinimalNormal_of_ne (Ω := Fin d) hMH_min hNH_min hMH_ne
  have hRegNH : IsRegular N_H (Fin d) :=
    isRegular_of_isMinimalNormal_of_ne (Ω := Fin d) hNH_min hMH_min hMH_ne.symm
  have hSocH : Subgroup.socle H = M_H ⊔ N_H :=
    socle_eq_sup_of_isMinimalNormal_of_ne (Fin d) hMH_min hNH_min hMH_ne
  have hcardMH : Nat.card (Fin d) = Nat.card M_H :=
    (Nat.card_fin d).trans (hd_eq.trans (Nat.card_congr eMH.toEquiv))
  exact ⟨d, H, G', eG, eΩ, M_H, N_H, hd2, hd_eq, hHprim, hinter, hMH_min, hNH_min, hMH_ne, hMH_na,
    ⟨eMH.symm.trans eNH⟩, hRegMH, hRegNH, hcardMH, hSocH,
    exists_inj_outAut_of_two_minimalNormal (Ω := Fin d) hMH_min hNH_min hMH_ne⟩

end HolomorphCompoundRealization

/-! ### 3. Product-action wreath realization -/

section ProductActionRealization

/-- For finite faithful primitive $(G, \Omega)$ with minimal normal socle
$\mathrm{Soc}(G) \simeq^* T^k$ ($k \ge 2$, $T$ nonabelian simple) whose stabilizer projects onto
a proper nontrivial subgroup $1 < R_0 < T$ in coordinate $0$, $(G, \Omega)$ embeds in a
base-socle-compatible wreath product $H \wr \mathrm{Sym}(k)$ with $H$ primitive and almost simple
with $\mathrm{Soc}(H) \simeq^* T$. -/
theorem exists_productAction_wreath {G Ω : Type*} [Group G] [Finite G] [MulAction G Ω]
    [FaithfulSMul G Ω] [Nontrivial Ω] [IsPreprimitive G Ω]
    (hSocMin : PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G)) {k : ℕ} (hk : 2 ≤ k)
    {T : Subgroup G} [Group.IsNonabelianSimple T]
    (e : Subgroup.socle G ≃* (Fin k → T)) (ω₀ : Ω)
    (hR0_ne_bot : (((Subgroup.socle G ⊓ stabilizer G ω₀).subgroupOf (Subgroup.socle G)).map
      e.toMonoidHom).map (Pi.evalMonoidHom (fun _ : Fin k ↦ T) ⟨0, by omega⟩) ≠ ⊥)
    (hR0_ne_top : (((Subgroup.socle G ⊓ stabilizer G ω₀).subgroupOf (Subgroup.socle G)).map
      e.toMonoidHom).map (Pi.evalMonoidHom (fun _ : Fin k ↦ T) ⟨0, by omega⟩) ≠ ⊤) :
    ¬ IsRegular (Subgroup.socle G) Ω ∧
      ∃ (d : ℕ) (H : Subgroup (Equiv.Perm (Fin d)))
        (G' : Subgroup (TauCeti.WreathProduct H (Fin k)))
        (eG : G ≃* G') (eΩ : Ω ≃ (Fin k → Fin d)),
        2 ≤ d ∧ Nat.card Ω = d ^ k ∧ IsPreprimitive H (Fin d) ∧
        Group.IsAlmostSimple H ∧ Nonempty (Subgroup.socle H ≃* T) ∧
        (∀ (g : G) (ω : Ω), eΩ (g • ω) = eG g • eΩ ω) ∧
        ∀ g : G, g ∈ Subgroup.socle G ↔
          (eG g).1.right = 1 ∧ ∀ i : Fin k, (eG g).1.left i ∈ Subgroup.socle H := by
  let D : Subgroup (Fin k → T) :=
    ((Subgroup.socle G ⊓ stabilizer G ω₀).subgroupOf (Subgroup.socle G)).map e.toMonoidHom
  let R : Fin k → Subgroup T := fun i ↦ D.map (Pi.evalMonoidHom (fun _ : Fin k ↦ T) i)
  have hD_iff : ∀ b : Subgroup.socle G, b.1 ∈ stabilizer G ω₀ ↔ e b ∈ D := fun b ↦ by
    constructor
    · intro hb; exact ⟨b, ⟨b.2, hb⟩, rfl⟩
    · rintro ⟨b', hb', hEq⟩
      have : b' = b := e.injective hEq
      exact this ▸ hb'.2
  have hR_conj : ∀ p ∈ stabilizer G ω₀, ∀ (i : Fin k) (t : T),
      t ∈ R i → Subgroup.coordConjAut e p i t ∈ R (Subgroup.coordPermHom e p i) := by
    rintro p hp i _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    let b' : Subgroup.socle G := ⟨p * b.1 * p⁻¹, Subgroup.instNormalSocle.conj_mem b.1 b.2 p⟩
    have hb' : b'.1 ∈ stabilizer G ω₀ :=
      (stabilizer G ω₀).mul_mem ((stabilizer G ω₀).mul_mem hp hb.2) ((stabilizer G ω₀).inv_mem hp)
    refine ⟨e b', ⟨b', ⟨b'.2, hb'⟩, rfl⟩, ?_⟩
    exact Subgroup.coordPermHom_conj_apply e p b i
  let P_D : Subgroup (Fin k → T) :=
    { carrier := {f : Fin k → T | ∀ i : Fin k, f i ∈ R i}
      one_mem' := fun i ↦ (R i).one_mem
      mul_mem' := fun h₁ h₂ i ↦ (R i).mul_mem (h₁ i) (h₂ i)
      inv_mem' := fun h i ↦ (R i).inv_mem (h i) }
  have hD_le_PD : D ≤ P_D := fun f hf i ↦ ⟨f, hf, rfl⟩
  let E : Subgroup G := (P_D.comap e.toMonoidHom).map (Subgroup.socle G).subtype
  have hE_le : E ≤ Subgroup.socle G := Subgroup.map_subtype_le _
  have hE_norm : ∀ p ∈ stabilizer G ω₀, ∀ x ∈ E, p * x * p⁻¹ ∈ E := by
    rintro p hp _ ⟨b, hb, rfl⟩
    refine ⟨⟨p * b.1 * p⁻¹, Subgroup.instNormalSocle.conj_mem b.1 b.2 p⟩, fun j ↦ ?_, rfl⟩
    let i : Fin k := (Subgroup.coordPermHom e p)⁻¹ j
    have hij : Subgroup.coordPermHom e p i = j := by
      change Subgroup.coordPermHom e p ((Subgroup.coordPermHom e p)⁻¹ j) = j
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    have hc := Subgroup.coordPermHom_conj_apply e p b i
    rw [hij] at hc
    change e ⟨p * b.1 * p⁻¹, _⟩ j ∈ R j
    rw [hc, ← hij]
    exact hR_conj p hp i (e b i) (hb i)
  let K : Subgroup G :=
    { carrier := {g : G | ∃ x ∈ E, ∃ p ∈ stabilizer G ω₀, g = x * p}
      one_mem' := ⟨1, E.one_mem, 1, (stabilizer G ω₀).one_mem, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨x₁, hx₁, p₁, hp₁, rfl⟩ ⟨x₂, hx₂, p₂, hp₂, rfl⟩
        refine ⟨x₁ * (p₁ * x₂ * p₁⁻¹), E.mul_mem hx₁ (hE_norm p₁ hp₁ x₂ hx₂),
          p₁ * p₂, (stabilizer G ω₀).mul_mem hp₁ hp₂, by group⟩
      inv_mem' := by
        rintro _ ⟨x, hx, p, hp, rfl⟩
        refine ⟨p⁻¹ * x⁻¹ * (p⁻¹)⁻¹,
          hE_norm p⁻¹ ((stabilizer G ω₀).inv_mem hp) x⁻¹ (E.inv_mem hx),
          p⁻¹, (stabilizer G ω₀).inv_mem hp, by group⟩ }
  have hstab_le_K : stabilizer G ω₀ ≤ K := fun p hp ↦ ⟨1, E.one_mem, p, hp, (one_mul p).symm⟩
  have hK_ne_top : K ≠ ⊤ := fun htop ↦ hR0_ne_top <| top_unique fun t _ ↦ by
    let b : Subgroup.socle G := e.symm (MonoidHom.mulSingle (fun _ : Fin k ↦ T) ⟨0, by omega⟩ t)
    obtain ⟨x, hxE, p, hp, hbp⟩ := htop.symm ▸ Subgroup.mem_top b.1
    have hpSoc : p ∈ Subgroup.socle G := by
      have : p = x⁻¹ * b.1 := by rw [hbp, inv_mul_cancel_left]
      exact this ▸ (Subgroup.socle G).mul_mem ((Subgroup.socle G).inv_mem (hE_le hxE)) b.2
    have hpE : p ∈ E := ⟨⟨p, hpSoc⟩, hD_le_PD ((hD_iff ⟨p, hpSoc⟩).mp hp), rfl⟩
    have hbE : b.1 ∈ E := hbp ▸ E.mul_mem hxE hpE
    obtain ⟨b', hb', hbb'⟩ := hbE
    have hEq : b' = b := Subtype.ext hbb'
    rw [hEq] at hb'
    change t ∈ R ⟨0, by omega⟩
    simpa [b] using hb' ⟨0, by omega⟩
  have hK_eq : K = stabilizer G ω₀ := by
    by_contra hne
    exact hK_ne_top ((IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G ω₀).2 K
      (lt_of_le_of_ne hstab_le_K (Ne.symm hne)))
  have hstab : ∀ b : Subgroup.socle G, b.1 ∈ stabilizer G ω₀ ↔ ∀ i : Fin k, e b i ∈ R i := fun b ↦
    ⟨fun hb ↦ hD_le_PD ((hD_iff b).mp hb), fun hb ↦
      hK_eq ▸ ⟨b.1, ⟨b, hb, rfl⟩, 1, (stabilizer G ω₀).one_mem, (mul_one b.1).symm⟩⟩
  have hNotReg : ¬ IsRegular (Subgroup.socle G) Ω := fun hReg ↦ by
    have hex : ∃ t : T, t ∈ R ⟨0, by omega⟩ ∧ t ≠ 1 := by
      by_contra hall; push Not at hall
      exact hR0_ne_bot (eq_bot_iff.mpr fun t ht ↦ Subgroup.mem_bot.mpr (hall t ht))
    obtain ⟨t, htR, ht1⟩ := hex
    let b : Subgroup.socle G := e.symm (MonoidHom.mulSingle (fun _ : Fin k ↦ T) ⟨0, by omega⟩ t)
    have hb_stab : b.1 ∈ stabilizer G ω₀ := (hstab b).mpr fun i ↦ by
      by_cases hi : i = ⟨0, by omega⟩
      · subst hi; simpa [b] using htR
      · simp [b, hi, one_mem]
    have hb1 : b = 1 :=
      (isSemiregular_iff_eq_one_of_smul_eq (Subgroup.socle G) Ω).mp hReg.isSemiregular b ω₀ hb_stab
    exact ht1 (by simpa [b] using congrFun (congrArg e hb1) ⟨0, by omega⟩)
  have hSocTr : IsPretransitive (Subgroup.socle G) Ω :=
    ((isQuasiPreprimitive_iff_nontrivial_and_forall_normal_ne_bot G Ω).mp inferInstance).2
      (Subgroup.socle G) inferInstance (socle_ne_bot_of_isQuasiPreprimitive Ω)
  have hπ_tr := Subgroup.isPretransitive_coordPermHom_range e hSocMin
  obtain ⟨d, H, G', eG, eΩ, φ₀, hd2, _, hHprim, hinter, hbase_φ, hφ₀_norm, hker, hstabH, _, _⟩ :=
    exists_primitive_wreath_embedding ω₀ hSocTr hk e (Subgroup.coordPermHom e) hπ_tr
      (fun b ↦ Subgroup.coordPermHom_eq_one_of_mem e b.2) (Subgroup.coordConjAut e)
      (fun g b i ↦ Subgroup.coordPermHom_conj_apply e g b i) R hR0_ne_top hstab
  have hφ₀_inj : Function.Injective φ₀ := (MonoidHom.ker_eq_bot_iff φ₀).mp <|
    (Group.IsNonabelianSimple.toIsSimpleGroup.eq_bot_or_eq_top_of_normal φ₀.ker).resolve_right
      fun htop ↦ hR0_ne_top <| top_unique fun t _ ↦ by
        have ht := (hker t).mp (htop.symm ▸ Subgroup.mem_top t) 1
        change t ∈ R ⟨0, by omega⟩
        simpa using ht
  let eφ₀ : T ≃* φ₀.range := mulEquivRange φ₀ hφ₀_inj
  have hφ₀_na : Group.IsNonabelianSimple φ₀.range := isNonabelianSimple_of_mulEquiv eφ₀
  have hφ₀_min : PaperLib.Subgroup.IsMinimalNormal φ₀.range :=
    isMinimalNormal_of_normal_of_isSimpleGroup hφ₀_norm
  have : Nontrivial (Fin d) := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_fin]; omega)
  have huniq : ∀ N : Subgroup H, PaperLib.Subgroup.IsMinimalNormal N → N = φ₀.range :=
    fun N hN ↦ by
    by_contra hne
    have hRegφ : IsRegular φ₀.range (Fin d) :=
      isRegular_of_isMinimalNormal_of_ne (Ω := Fin d) hφ₀_min hN (Ne.symm hne)
    have hex : ∃ t : T, t ∈ R ⟨0, by omega⟩ ∧ t ≠ 1 := by
      by_contra hall; push Not at hall
      exact hR0_ne_bot (eq_bot_iff.mpr fun t ht ↦ Subgroup.mem_bot.mpr (hall t ht))
    obtain ⟨t, htR, ht1⟩ := hex
    have hfix : (⟨φ₀ t, ⟨t, rfl⟩⟩ : φ₀.range) • eΩ ω₀ ⟨0, by omega⟩ = eΩ ω₀ ⟨0, by omega⟩ :=
      (hstabH t).mpr htR
    have h1 := (isSemiregular_iff_eq_one_of_smul_eq φ₀.range (Fin d)).mp
      hRegφ.isSemiregular ⟨φ₀ t, ⟨t, rfl⟩⟩ (eΩ ω₀ ⟨0, by omega⟩) hfix
    exact ht1 (hφ₀_inj ((congrArg Subtype.val h1).trans (map_one φ₀).symm))
  have hAS_soc := isAlmostSimpleSocle_of_isQuasiPreprimitive_of_unique_isMinimalNormal (Fin d)
    hφ₀_min huniq
  have hAS : Group.IsAlmostSimple H :=
    isAlmostSimple_of_isQuasiPreprimitive_of_unique_isMinimalNormal (Fin d) hφ₀_min huniq
  have hSocH_eq : Subgroup.socle H = φ₀.range := hAS_soc.2
  have hcardΩ : Nat.card Ω = d ^ k := by
    rw [Nat.card_congr eΩ, Nat.card_fun, Nat.card_fin, Nat.card_fin]
  exact ⟨hNotReg, d, H, G', eG, eΩ, hd2, hcardΩ, hHprim, hAS,
    ⟨(MulEquiv.subgroupCongr hSocH_eq).trans eφ₀.symm⟩, hinter,
    fun g ↦ by simpa only [hSocH_eq] using hbase_φ g⟩

end ProductActionRealization

/-! ### 4. Compound-diagonal wreath realization -/

section CompoundDiagonalRealization

/-- For finite faithful primitive $(G, \Omega)$ with minimal normal socle
$\mathrm{Soc}(G) \simeq^* T^k$ ($k \ge 2$, $T$ nonabelian simple) whose stabilizer is determined by
a proper nontrivial $G$-invariant setoid $r$ on $\mathrm{Fin}(k)$, $(G, \Omega)$ embeds in a
base-socle-compatible wreath product $H \wr \mathrm{Sym}(m)$ ($k = m \ell$, $m, \ell \ge 2$) over a
primitive simple-diagonal component $(H, \mathrm{Fin}(d))$ with $\mathrm{Soc}(H) \simeq^* T^\ell$.
-/
theorem exists_compoundDiagonal_wreath {G Ω : Type*} [Group G] [Finite G] [MulAction G Ω]
    [FaithfulSMul G Ω] [Nontrivial Ω] [IsPreprimitive G Ω]
    (hSocMin : PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G)) {k : ℕ} (hk : 2 ≤ k)
    {T : Subgroup G} [Group.IsNonabelianSimple T]
    (e : Subgroup.socle G ≃* (Fin k → T)) (ω₀ : Ω)
    (r : Setoid (Fin k)) (α : Fin k → MulAut T)
    (hD_iff : ∀ b : Subgroup.socle G, b.1 ∈ stabilizer G ω₀ ↔
      ∀ i j : Fin k, r.r i j → (α i).symm (e b i) = (α j).symm (e b j))
    (hinv : ∀ (g : G) (i j : Fin k),
      r.r (Subgroup.coordPermHom e g i) (Subgroup.coordPermHom e g j) ↔ r.r i j)
    (hnot_univ : ∃ i j : Fin k, ¬ r.r i j)
    (hnot_eq : ∃ i j : Fin k, i ≠ j ∧ r.r i j) :
    ∃ (m ℓ d : ℕ) (H : Subgroup (Equiv.Perm (Fin d)))
      (G' : Subgroup (TauCeti.WreathProduct H (Fin m)))
      (eG : G ≃* G') (eΩ : Ω ≃ (Fin m → Fin d)),
      2 ≤ m ∧ 2 ≤ ℓ ∧ 2 ≤ d ∧ k = m * ℓ ∧
      Nat.card Ω = Nat.card T ^ (m * (ℓ - 1)) ∧ IsPreprimitive H (Fin d) ∧
      PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle H) ∧
      Nonempty (Subgroup.socle H ≃* (Fin ℓ → T)) ∧
      (∃ T_H : Subgroup H, Group.IsNonabelianSimple T_H ∧
        Nat.card (Fin d) = Nat.card T_H ^ (ℓ - 1) ∧
        ∃ (eH : Subgroup.socle H ≃* (Fin ℓ → T_H)) (actH : H →* Equiv.Perm (Fin ℓ)),
          IsPreprimitive actH.range (Fin ℓ) ∧
          (∀ (h : H) (b : Subgroup.socle H) (j : Fin ℓ), (∀ j' ≠ j, eH b j' = 1) →
            ∀ j' ≠ actH h j,
              eH ⟨h * b.1 * h⁻¹, Subgroup.instNormalSocle.conj_mem b.1 b.2 h⟩ j' = 1) ∧
          ∀ x : Fin d, ∃ αH : Fin ℓ → MulAut T_H, ∀ b : Subgroup.socle H,
            (b : H) ∈ stabilizer H x ↔ ∃ t : T_H, ∀ j : Fin ℓ, eH b j = αH j t) ∧
      (∀ (g : G) (ω : Ω), eΩ (g • ω) = eG g • eΩ ω) ∧
      ∀ g : G, g ∈ Subgroup.socle G ↔
        (eG g).1.right = 1 ∧ ∀ i : Fin m, (eG g).1.left i ∈ Subgroup.socle H := by
  have hπ_tr := Subgroup.isPretransitive_coordPermHom_range e hSocMin
  obtain ⟨m, ℓ, eIdx, πb, σ, hm, hℓ, hk_eq, hr_iff, hπb_tr, hπb_one, heIdx_conj, hfiber_tr⟩ :=
    exists_blockEquiv_of_invariant_setoid hk (Subgroup.coordPermHom e) hπ_tr r hinv
      hnot_univ hnot_eq
  let eBlock : Subgroup.socle G ≃* (Fin m → Fin ℓ → T) := e.trans
    { toFun := fun f a j ↦ f (eIdx.symm (a, j))
      invFun := fun f i ↦ f (eIdx i).1 (eIdx i).2
      left_inv := fun f ↦ funext fun i ↦ congrArg f (eIdx.symm_apply_apply i)
      right_inv := fun f ↦ funext fun a ↦ funext fun j ↦ by simp
      map_mul' := fun _ _ ↦ rfl }
  let αBlock : G → Fin m → MulAut (Fin ℓ → T) := fun g a ↦
    { toFun := fun f j' ↦
        Subgroup.coordConjAut e g (eIdx.symm (a, (σ g a)⁻¹ j')) (f ((σ g a)⁻¹ j'))
      invFun := fun f' j ↦
        (Subgroup.coordConjAut e g (eIdx.symm (a, j))).symm (f' (σ g a j))
      left_inv := fun f ↦ funext fun j ↦ by
        have hj : (σ g a)⁻¹ (σ g a j) = j := by
          rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
        simp [hj]
      right_inv := fun f' ↦ funext fun j' ↦ by simp
      map_mul' := fun _ _ ↦ funext fun _ ↦ map_mul _ _ _ }
  have hconjBlock : ∀ (g : G) (b : Subgroup.socle G) (a : Fin m),
      eBlock ⟨g * b.1 * g⁻¹, Subgroup.instNormalSocle.conj_mem b.1 b.2 g⟩ (πb g a) =
        αBlock g a (eBlock b a) := by
    intro g b a
    funext j'
    let j : Fin ℓ := (σ g a)⁻¹ j'
    have hj' : σ g a j = j' := by
      change σ g a ((σ g a)⁻¹ j') = j'
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
    have hidx : eIdx.symm (πb g a, j') = Subgroup.coordPermHom e g (eIdx.symm (a, j)) := by
      rw [← hj', ← heIdx_conj g a j, eIdx.symm_apply_apply]
    change e ⟨g * b.1 * g⁻¹, _⟩ (eIdx.symm (πb g a, j')) =
      Subgroup.coordConjAut e g (eIdx.symm (a, j)) (e b (eIdx.symm (a, j)))
    rw [hidx]
    exact Subgroup.coordPermHom_conj_apply e g b (eIdx.symm (a, j))
  let R : Fin m → Subgroup (Fin ℓ → T) := fun a ↦
    { carrier := {f : Fin ℓ → T | ∃ t : T, ∀ j : Fin ℓ, f j = α (eIdx.symm (a, j)) t}
      one_mem' := ⟨1, fun j ↦ by simp⟩
      mul_mem' := by
        rintro _ _ ⟨t₁, h₁⟩ ⟨t₂, h₂⟩
        exact ⟨t₁ * t₂, fun j ↦ by simp [h₁ j, h₂ j]⟩
      inv_mem' := by
        rintro _ ⟨t, ht⟩
        exact ⟨t⁻¹, fun j ↦ by simp [ht j]⟩ }
  let a₀ : Fin m := ⟨0, by omega⟩
  let j₀ : Fin ℓ := ⟨0, by omega⟩
  let j₁ : Fin ℓ := ⟨1, by omega⟩
  have hj₀₁ : j₀ ≠ j₁ := fun h ↦ by
    have := congrArg Fin.val h; simp [j₀, j₁] at this
  have hR0_ne_top : R a₀ ≠ ⊤ := fun htop ↦ by
    have : Nontrivial T := inferInstance
    obtain ⟨t, ht⟩ := exists_ne (1 : T)
    obtain ⟨u, hu⟩ := htop.symm ▸ Subgroup.mem_top (MonoidHom.mulSingle (fun _ : Fin ℓ ↦ T) j₀ t)
    have hu1 : u = 1 := (α (eIdx.symm (a₀, j₁))).injective (by
      have h := hu j₁
      simp only [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hj₀₁.symm] at h
      simpa [map_one] using h.symm)
    have h0 := hu j₀
    simp only [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same, hu1, map_one] at h0
    exact ht h0
  have hstabBlock : ∀ b : Subgroup.socle G,
      b.1 ∈ stabilizer G ω₀ ↔ ∀ a : Fin m, eBlock b a ∈ R a := by
    intro b
    rw [hD_iff b]
    constructor
    · intro h a
      refine ⟨(α (eIdx.symm (a, j₀))).symm (eBlock b a j₀), fun j ↦ ?_⟩
      have hr : r.r (eIdx.symm (a, j)) (eIdx.symm (a, j₀)) := (hr_iff _ _).mpr (by simp)
      have hEq := h _ _ hr
      change (α (eIdx.symm (a, j))).symm (eBlock b a j) =
        (α (eIdx.symm (a, j₀))).symm (eBlock b a j₀) at hEq
      rw [← hEq, MulEquiv.apply_symm_apply]
    · intro h i₁ i₂ hr
      have ha : (eIdx i₁).1 = (eIdx i₂).1 := (hr_iff i₁ i₂).mp hr
      obtain ⟨t, ht⟩ := h (eIdx i₁).1
      have h1 : e b i₁ = α i₁ t := by
        have := ht (eIdx i₁).2
        change e b (eIdx.symm ((eIdx i₁).1, (eIdx i₁).2)) = _ at this
        simpa using this
      have h2 : e b i₂ = α i₂ t := by
        have := ht (eIdx i₂).2
        change e b (eIdx.symm ((eIdx i₁).1, (eIdx i₂).2)) =
          α (eIdx.symm ((eIdx i₁).1, (eIdx i₂).2)) t at this
        rw [ha] at this
        simpa using this
      rw [h1, h2, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  have hSocTr : IsPretransitive (Subgroup.socle G) Ω :=
    ((isQuasiPreprimitive_iff_nontrivial_and_forall_normal_ne_bot G Ω).mp inferInstance).2
      (Subgroup.socle G) inferInstance (socle_ne_bot_of_isQuasiPreprimitive Ω)
  obtain ⟨d, H, G', eG, eΩ, φ₀, hd2, _, hHprim, hinter, hbase_φ, hφ₀_norm, hker, hstabH, _,
      hG_to_H⟩ :=
    exists_primitive_wreath_embedding ω₀ hSocTr hm eBlock πb hπb_tr
      (fun b ↦ hπb_one b.1 (Subgroup.coordPermHom_eq_one_of_mem e b.2)) αBlock hconjBlock R
      hR0_ne_top hstabBlock
  have hφ₀_inj : Function.Injective φ₀ := (MonoidHom.ker_eq_bot_iff φ₀).mp <|
    eq_bot_iff.mpr fun f hf ↦ by
      have hall := (hker f).mp hf
      obtain ⟨t, ht⟩ := by simpa using hall 1
      have htZ : α (eIdx.symm (a₀, j₀)) t ∈ Subgroup.center T :=
        Subgroup.mem_center_iff.mpr fun u ↦ by
          obtain ⟨t', ht'⟩ := hall (MonoidHom.mulSingle (fun _ : Fin ℓ ↦ T) j₀ u)
          have htt' : t' = t := (α (eIdx.symm (a₀, j₁))).injective (by
            have h1 := ht' j₁
            simp only [Pi.mul_apply, Pi.inv_apply, MonoidHom.mulSingle_apply,
              Pi.mulSingle_eq_of_ne hj₀₁.symm, inv_one, one_mul, mul_one, ht j₁] at h1
            exact h1.symm)
          have h0 := ht' j₀
          simp only [Pi.mul_apply, Pi.inv_apply, MonoidHom.mulSingle_apply,
            Pi.mulSingle_eq_same, ht j₀, htt'] at h0
          calc u * α (eIdx.symm (a₀, j₀)) t = u * (u⁻¹ * α (eIdx.symm (a₀, j₀)) t * u) := by
                rw [h0]
            _ = α (eIdx.symm (a₀, j₀)) t * u := by group
      rw [Group.IsNonabelianSimple.center_eq_bot, Subgroup.mem_bot] at htZ
      have ht1 : t = 1 := (α (eIdx.symm (a₀, j₀))).injective (by simpa [map_one] using htZ)
      funext j
      rw [ht j, ht1, map_one]; rfl
  let eφ₀ : (Fin ℓ → T) ≃* φ₀.range := mulEquivRange φ₀ hφ₀_inj
  have hφ₀_min : PaperLib.Subgroup.IsMinimalNormal φ₀.range := by
    refine ⟨hφ₀_norm, fun hbot ↦ ?_, fun K hK hKle ↦ ?_⟩
    · have : Nontrivial T := inferInstance
      obtain ⟨t, ht⟩ := exists_ne (1 : T)
      have h1 : φ₀ (fun _ ↦ t) = 1 := Subgroup.mem_bot.mp (hbot ▸ ⟨fun _ ↦ t, rfl⟩)
      exact ht (congrFun (hφ₀_inj (h1.trans (map_one φ₀).symm)) j₀)
    · by_cases hKb : K = ⊥
      · exact Or.inl hKb
      · right
        let K' : Subgroup (Fin ℓ → T) := (K.subgroupOf φ₀.range).map eφ₀.symm.toMonoidHom
        have hK'_norm : K'.Normal := ⟨by
          rintro _ ⟨x, hx, rfl⟩ f
          refine ⟨eφ₀ f * x * (eφ₀ f)⁻¹, hK.conj_mem x.1 hx (eφ₀ f).1, ?_⟩
          simp [map_mul, map_inv]⟩
        have hK'_ne : K' ≠ ⊥ := fun hb ↦ hKb <| eq_bot_iff.mpr fun x hx ↦ by
          have hm : eφ₀.symm ⟨x, hKle hx⟩ ∈ K' := ⟨⟨x, hKle hx⟩, hx, rfl⟩
          rw [hb, Subgroup.mem_bot] at hm
          have h1 : (⟨x, hKle hx⟩ : φ₀.range) = 1 := eφ₀.symm.injective (hm.trans (map_one _).symm)
          exact Subgroup.mem_bot.mpr (congrArg Subtype.val h1)
        obtain ⟨L, hLmin, hLK'⟩ := Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot hK'_ne
        obtain ⟨j_star, hj_star⟩ := Subgroup.eq_coordFactor_of_isMinimalNormal_finPi hLmin
        have hK'_top : K' = ⊤ := eq_top_of_coordFactor_le_finPi fun j ↦ by
          rintro _ ⟨t, rfl⟩
          obtain ⟨g, hga, hgj⟩ := hfiber_tr a₀ j_star j
          obtain ⟨h, hh⟩ := hG_to_H g hga
          let t' : T := (Subgroup.coordConjAut e g (eIdx.symm (a₀, j_star))).symm t
          have ht'_mem : MonoidHom.mulSingle (fun _ : Fin ℓ ↦ T) j_star t' ∈ K' :=
            hLK' (hj_star ▸ ⟨t', rfl⟩)
          obtain ⟨⟨x, hxφ⟩, hxK, hx_eq⟩ := ht'_mem
          have hfx : φ₀ (MonoidHom.mulSingle (fun _ : Fin ℓ ↦ T) j_star t') = x := by
            have h1 : eφ₀ (eφ₀.symm ⟨x, hxφ⟩) = ⟨x, hxφ⟩ := eφ₀.apply_symm_apply ⟨x, hxφ⟩
            have h2 : eφ₀.symm ⟨x, hxφ⟩ = MonoidHom.mulSingle (fun _ : Fin ℓ ↦ T) j_star t' := hx_eq
            rw [h2] at h1
            exact congrArg Subtype.val h1
          have hconjK : h * x * h⁻¹ ∈ K := hK.conj_mem x hxK h
          have hconj_eq : h * x * h⁻¹ = φ₀ (MonoidHom.mulSingle (fun _ : Fin ℓ ↦ T) j t) := by
            rw [← hfx, hh]
            congr 1
            funext j'
            by_cases hjj : j' = j
            · rw [hjj]
              have hinv : (σ g ⟨0, by omega⟩)⁻¹ j = j_star := by
                rw [← hgj, Equiv.Perm.inv_def, Equiv.symm_apply_apply]
              change Subgroup.coordConjAut e g (eIdx.symm (a₀, (σ g a₀)⁻¹ j))
                  (MonoidHom.mulSingle (fun _ : Fin ℓ ↦ T) j_star t' ((σ g a₀)⁻¹ j)) =
                MonoidHom.mulSingle (fun _ : Fin ℓ ↦ T) j t j
              rw [show (σ g a₀)⁻¹ j = j_star from hinv]
              simp [t']
            · have hinv : (σ g a₀).symm j' ≠ j_star := fun hEq ↦ hjj <| by
                rw [← hgj, ← hEq, Equiv.apply_symm_apply]
              change Subgroup.coordConjAut e g (eIdx.symm (a₀, (σ g a₀)⁻¹ j'))
                  (MonoidHom.mulSingle (fun _ : Fin ℓ ↦ T) j_star t' ((σ g a₀)⁻¹ j')) =
                MonoidHom.mulSingle (fun _ : Fin ℓ ↦ T) j t j'
              simp [Equiv.Perm.inv_def, hinv, hjj]
          have hmem_sub : (⟨φ₀ (MonoidHom.mulSingle (fun _ : Fin ℓ ↦ T) j t),
              ⟨_, rfl⟩⟩ : φ₀.range) ∈ K.subgroupOf φ₀.range := by
            change φ₀ (MonoidHom.mulSingle (fun _ : Fin ℓ ↦ T) j t) ∈ K
            exact hconj_eq ▸ hconjK
          exact ⟨⟨φ₀ (MonoidHom.mulSingle (fun _ : Fin ℓ ↦ T) j t), ⟨_, rfl⟩⟩, hmem_sub,
            eφ₀.symm_apply_apply _⟩
        refine le_antisymm hKle fun x hx ↦ ?_
        have hmem : eφ₀.symm ⟨x, hx⟩ ∈ K' := hK'_top.symm ▸ Subgroup.mem_top _
        obtain ⟨y, hyK, hyEq⟩ := hmem
        have : y = ⟨x, hx⟩ := eφ₀.symm.injective hyEq
        rw [this] at hyK
        exact hyK
  have : Nontrivial (Fin d) := Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_fin]; omega)
  have huniq : ∀ N : Subgroup H, PaperLib.Subgroup.IsMinimalNormal N → N = φ₀.range :=
    fun N hN ↦ by
    by_contra hne
    have hRegφ : IsRegular φ₀.range (Fin d) :=
      isRegular_of_isMinimalNormal_of_ne (Ω := Fin d) hφ₀_min hN (Ne.symm hne)
    have : Nontrivial T := inferInstance
    obtain ⟨t, ht⟩ := exists_ne (1 : T)
    let f : Fin ℓ → T := fun j ↦ α (eIdx.symm (a₀, j)) t
    have hfR : f ∈ R a₀ := ⟨t, fun _ ↦ rfl⟩
    have hfix : (⟨φ₀ f, ⟨f, rfl⟩⟩ : φ₀.range) • eΩ ω₀ a₀ = eΩ ω₀ a₀ := (hstabH f).mpr hfR
    have h1 := (isSemiregular_iff_eq_one_of_smul_eq φ₀.range (Fin d)).mp
      hRegφ.isSemiregular ⟨φ₀ f, ⟨f, rfl⟩⟩ (eΩ ω₀ a₀) hfix
    have hf1 : f = 1 := hφ₀_inj ((congrArg Subtype.val h1).trans (map_one φ₀).symm)
    exact ht ((α (eIdx.symm (a₀, j₀))).injective (by simpa [f, map_one] using congrFun hf1 j₀))
  have hSocH_eq : Subgroup.socle H = φ₀.range :=
    le_antisymm (Subgroup.socle_le_iff.mpr fun N hN ↦ (huniq N hN).le)
      (Subgroup.le_socle_of_isMinimalNormal hφ₀_min)
  have hSocH_min : PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle H) := hSocH_eq ▸ hφ₀_min
  let eSocH : Subgroup.socle H ≃* (Fin ℓ → T) :=
    (MulEquiv.subgroupCongr hSocH_eq).trans eφ₀.symm
  let T_H : Subgroup H :=
    (φ₀.comp (MonoidHom.mulSingle (fun _ : Fin ℓ ↦ T) j₀)).range
  let eT : T ≃* T_H := mulEquivRange (φ₀.comp (MonoidHom.mulSingle (fun _ : Fin ℓ ↦ T) j₀))
    (hφ₀_inj.comp fun t₁ t₂ h ↦ by simpa using congrFun h j₀)
  have hTH_na : Group.IsNonabelianSimple T_H := isNonabelianSimple_of_mulEquiv eT
  let eH : Subgroup.socle H ≃* (Fin ℓ → T_H) := eSocH.trans (MulEquiv.piCongrRight fun _ ↦ eT)
  let α₀' : Fin ℓ → MulAut T_H := fun j ↦ (eT.symm.trans (α (eIdx.symm (a₀, j)))).trans eT
  have hdiag₀' : ∀ b : Subgroup.socle H,
      b.1 ∈ stabilizer H (eΩ ω₀ a₀) ↔ ∃ t : T_H, ∀ j : Fin ℓ, eH b j = α₀' j t := by
    intro b
    have hfb : φ₀ (eSocH b) = b.1 :=
      congrArg (fun z : φ₀.range ↦ (z : H)) (eφ₀.apply_symm_apply ⟨b.1, hSocH_eq ▸ b.2⟩)
    rw [← hfb, hstabH (eSocH b)]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨eT t, fun j ↦ ?_⟩
      change eT (eSocH b j) = eT (α (eIdx.symm (a₀, j)) (eT.symm (eT t)))
      rw [eT.symm_apply_apply, ht j]
    · rintro ⟨t, ht⟩
      refine ⟨eT.symm t, fun j ↦ ?_⟩
      exact eT.injective (by simpa [eH, α₀'] using ht j)
  have hSocH_tr : IsPretransitive (Subgroup.socle H) (Fin d) :=
    ((isQuasiPreprimitive_iff_nontrivial_and_forall_normal_ne_bot H (Fin d)).mp inferInstance).2
      (Subgroup.socle H) inferInstance (socle_ne_bot_of_isQuasiPreprimitive (Fin d))
  have hcard_d : Nat.card (Fin d) = Nat.card T_H ^ (ℓ - 1) :=
    natCard_eq_pow_sub_one_of_fullDiagonal (by omega) eH hSocH_tr (eΩ ω₀ a₀) α₀' hdiag₀'
  have hcardΩ : Nat.card Ω = Nat.card T ^ (m * (ℓ - 1)) := by
    rw [Nat.card_congr eΩ, Nat.card_fun, hcard_d, Nat.card_fin, Nat.card_congr eT.toEquiv,
      ← pow_mul, mul_comm]
  have hprimH : IsPreprimitive (Subgroup.coordPermHom eH).range (Fin ℓ) :=
    Subgroup.isPreprimitive_coordPermHom_of_fullDiagonal hSocH_min hℓ eH (eΩ ω₀ a₀) α₀' hdiag₀'
  have hdiag_all := exists_fullDiagonal_forall_of_basepoint eH hSocH_tr (eΩ ω₀ a₀) α₀' hdiag₀'
  exact ⟨m, ℓ, d, H, G', eG, eΩ, hm, hℓ, hd2, hk_eq, hcardΩ, hHprim, hSocH_min, ⟨eSocH⟩,
    ⟨T_H, hTH_na, hcard_d, eH, Subgroup.coordPermHom eH, hprimH,
      fun h b j hb j' hj' ↦ Subgroup.coordPermHom_conj_eq_one eH h b j hb j' hj', hdiag_all⟩,
    hinter, fun g ↦ by simpa only [hSocH_eq] using hbase_φ g⟩

end CompoundDiagonalRealization

end MulAction
