module

public import PaperLib.GroupTheory.FiniteSimpleGroup.ONanScott.Types

import PaperLib.GroupTheory.FiniteSimpleGroup.PraegerSocleAction
import PaperLib.GroupTheory.FiniteSimpleGroup.QuasiprimitiveArcTransitive.Basic

/-!
# Innately Transitive Permutation Groups, Plinths, and Chief Factors

This module develops the (under standard Lean axioms) structural theory of innately transitive
permutation groups
$(G, \Omega)$, their plinths (transitive minimal normal subgroups), and chief factors $K / L$:
plinth centralizer bounds and mutual regularity, the Praeger–Schneider three-way classification
(unique abelian plinth of holomorph affine primitive type, unique nonabelian plinth, or two
distinct regular nonabelian plinths with primitive ambient action), chief-factor pushforward and
plinth containment, and separating nontrivial finite permutation-group witnesses.

## Main declarations

- `MulAction.IsPlinth`, `MulAction.isPlinth_def`, `MulAction.isPlinth_iff`,
  `MulAction.IsPlinth.map_of_equiv`, `MulAction.isPlinth_map_iff_of_equiv`,
  `MulAction.IsInnatelyTransitive`, `MulAction.isInnatelyTransitive_def`,
  `MulAction.isInnatelyTransitive_iff`, `MulAction.IsPermActionEquiv.isInnatelyTransitive_iff`,
  `MulAction.IsQuasiPreprimitive.toIsInnatelyTransitive`,
  `MulAction.IsPreprimitive.toIsInnatelyTransitive`: plinths and innately transitive actions.
- `MulAction.IsPlinth.isSemiregular_centralizer`, `MulAction.IsPlinth.natCard_centralizer_le`,
  `MulAction.isRegular_of_isPlinth_of_ne`, `MulAction.centralizer_eq_of_isPlinth_of_ne`,
  `MulAction.eq_or_eq_of_isPlinth`: centralizer bounds and mutual regularity.
- `MulAction.isPreprimitive_of_isPlinth_of_ne`, `MulAction.two_plinths_structure`,
  `MulAction.abelian_plinth_structure`, `MulAction.innatelyTransitive_trichotomy`,
  `MulAction.innatelyTransitive_trichotomy_exclusive`: structure trichotomy.
- `Subgroup.IsChiefFactor`, `Subgroup.isChiefFactor_def`, `Subgroup.isChiefFactor_iff`,
  `Subgroup.isChiefFactor_bot_iff_isMinimalNormal`,
  `Subgroup.isChiefFactor_iff_isMinimalNormal_map`, `Subgroup.IsChiefFactor.map_surjective`:
  chief factors and surjective pushforward.
- `MulAction.le_or_eq_centralizer_of_isChiefFactor_of_card_le`,
  `MulAction.exists_isPlinth_le_of_isChiefFactor_of_card_le`,
  `MulAction.exists_isPlinth_le_of_isChiefFactor_mulEquiv`,
  `MulAction.le_of_isChiefFactor_of_unique_isPlinth`: chief-factor plinth containment.
- `MulAction.innatelyTransitiveDegTwentyHom`, `MulAction.innatelyTransitiveDegTwentySubgroup`,
  `MulAction.innatelyTransitive_not_isQuasiPreprimitive_witness_deg_twenty`,
  `MulAction.innatelyTransitive_unique_abelian_plinth_witness_perm_fin_three`,
  `MulAction.innatelyTransitive_two_plinths_witness_alternatingGroup_fin_five`,
  `MulAction.not_isInnatelyTransitive_multiplicative_zmod_four`: separating witnesses.
-/

@[expose] public section

open scoped commutatorElement

namespace MulAction

/-! ### 1. Plinths and innately transitive actions -/

section PlinthAndInnatelyTransitive

/-- A subgroup $M \le G$ is a *plinth* of $(G, \Omega)$ if $M$ is a minimal normal subgroup of $G$
acting pretransitively on $\Omega$. -/
def IsPlinth {G : Type*} (Ω : Type*) [Group G] [MulAction G Ω] (M : Subgroup G) : Prop :=
  PaperLib.Subgroup.IsMinimalNormal M ∧ IsPretransitive M Ω

/-- Definitional equality unfolding `MulAction.IsPlinth`. -/
theorem isPlinth_def {G : Type*} (Ω : Type*) [Group G] [MulAction G Ω] (M : Subgroup G) :
    IsPlinth Ω M = (PaperLib.Subgroup.IsMinimalNormal M ∧ IsPretransitive M Ω) := rfl

/-- Characterization of `MulAction.IsPlinth` as minimal normality together with pretransitivity. -/
@[simp, grind =] lemma isPlinth_iff {G : Type*} (Ω : Type*) [Group G] [MulAction G Ω]
    {M : Subgroup G} :
    IsPlinth Ω M ↔ PaperLib.Subgroup.IsMinimalNormal M ∧ IsPretransitive M Ω := Iff.rfl

section PlinthAccessors
variable {G Ω : Type*} [Group G] [MulAction G Ω] {M : Subgroup G}

/-- Every plinth of $(G, \Omega)$ is a minimal normal subgroup of $G$. -/
theorem IsPlinth.isMinimalNormal (hM : IsPlinth Ω M) : PaperLib.Subgroup.IsMinimalNormal M := hM.1

/-- Every plinth of $(G, \Omega)$ is normal in $G$. -/
theorem IsPlinth.normal (hM : IsPlinth Ω M) : M.Normal := hM.1.normal

/-- Every plinth of $(G, \Omega)$ is nontrivial ($M \neq \bot$). -/
theorem IsPlinth.ne_bot (hM : IsPlinth Ω M) : M ≠ ⊥ := hM.1.ne_bot

/-- Every plinth of $(G, \Omega)$ acts pretransitively on $\Omega$. -/
theorem IsPlinth.isPretransitive (hM : IsPlinth Ω M) : IsPretransitive M Ω := hM.2

/-- Every plinth of $(G, \Omega)$ is contained in $\mathrm{Soc}(G)$. -/
theorem IsPlinth.le_socle (hM : IsPlinth Ω M) : M ≤ Subgroup.socle G :=
  Subgroup.le_socle_of_isMinimalNormal hM.1

/-- Any action admitting a plinth is pretransitive. -/
theorem IsPlinth.isPretransitive_ambient (hM : IsPlinth Ω M) : IsPretransitive G Ω :=
  ⟨fun x y ↦ let ⟨m, hm⟩ := hM.2.exists_smul_eq x y; ⟨m.1, hm⟩⟩

/-- If a finite group $G$ admits a plinth on nonempty $\Omega$, then $\Omega$ is finite. -/
theorem IsPlinth.finite_carrier [Finite G] [Nonempty Ω] (hM : IsPlinth Ω M) : Finite Ω :=
  let ⟨ω⟩ := ‹Nonempty Ω›
  Finite.of_surjective (fun m : M ↦ m • ω) (hM.2.exists_smul_eq ω)

/-- An equivariant bijection $(e, f) \colon (G, \Omega) \xrightarrow{\sim} (H, \Delta)$ transports
any plinth $M \le G$ to the plinth $e(M) \le H$. -/
theorem IsPlinth.map_of_equiv {H Δ : Type*} [Group H] [MulAction H Δ] (hM : IsPlinth Ω M)
    (e : G ≃* H) (f : Ω ≃ Δ) (hEq : ∀ (g : G) (ω : Ω), f (g • ω) = e g • f ω) :
    IsPlinth Δ (M.map e.toMonoidHom) := by
  refine ⟨hM.1.map_mulEquiv e, ⟨fun x y ↦ ?_⟩⟩
  obtain ⟨⟨m, hm⟩, hmy⟩ := hM.2.exists_smul_eq (f.symm x) (f.symm y)
  refine ⟨⟨e m, Subgroup.mem_map_of_mem e.toMonoidHom hm⟩, ?_⟩
  change e m • x = y; rw [← f.apply_symm_apply x, ← hEq m (f.symm x)]
  change f ((⟨m, hm⟩ : M) • f.symm x) = y; rw [hmy, f.apply_symm_apply]

/-- Across an equivariant bijection $(e, f) \colon (G, \Omega) \xrightarrow{\sim} (H, \Delta)$,
$e(M)$ is a plinth of $(H, \Delta)$ if and only if $M$ is a plinth of $(G, \Omega)$. -/
theorem isPlinth_map_iff_of_equiv {H Δ : Type*} [Group H] [MulAction H Δ] (e : G ≃* H)
    (f : Ω ≃ Δ) (hEq : ∀ (g : G) (ω : Ω), f (g • ω) = e g • f ω) :
    IsPlinth Δ (M.map e.toMonoidHom) ↔ IsPlinth Ω M := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_of_equiv e f hEq⟩
  have hEq' : ∀ (g : H) (δ : Δ), f.symm (g • δ) = e.symm g • f.symm δ := fun g δ ↦ f.injective <| by
    rw [f.apply_symm_apply, hEq, e.apply_symm_apply, f.apply_symm_apply]
  have hback := h.map_of_equiv e.symm f.symm hEq'
  have hmap : (M.map e.toMonoidHom).map e.symm.toMonoidHom = M := by ext x; simp
  rwa [hmap] at hback

end PlinthAccessors

/-- A group action $(G, \Omega)$ is *innately transitive* if $G$ possesses at least one plinth
(a minimal normal subgroup acting pretransitively on $\Omega$). -/
class IsInnatelyTransitive (G Ω : Type*) [Group G] [MulAction G Ω] : Prop where
  /-- Existence of a plinth of $(G, \Omega)$. -/
  exists_isPlinth : ∃ M : Subgroup G, IsPlinth Ω M

/-- Characterization of `MulAction.IsInnatelyTransitive` as existence of a plinth. -/
@[simp, grind =] lemma isInnatelyTransitive_iff (G Ω : Type*) [Group G] [MulAction G Ω] :
    IsInnatelyTransitive G Ω ↔ ∃ M : Subgroup G, IsPlinth Ω M :=
  ⟨fun h ↦ h.exists_isPlinth, fun h ↦ ⟨h⟩⟩

/-- Equational unfolding of `MulAction.IsInnatelyTransitive`. -/
theorem isInnatelyTransitive_def (G Ω : Type*) [Group G] [MulAction G Ω] :
    IsInnatelyTransitive G Ω = ∃ M : Subgroup G, IsPlinth Ω M :=
  propext (isInnatelyTransitive_iff G Ω)

/-- Every innately transitive action $(G, \Omega)$ is pretransitive. -/
theorem IsInnatelyTransitive.isPretransitive (G Ω : Type*) [Group G] [MulAction G Ω]
    [h : IsInnatelyTransitive G Ω] : IsPretransitive G Ω :=
  let ⟨_, hM⟩ := h.exists_isPlinth; hM.isPretransitive_ambient

/-- If finite $G$ acts innately transitively on nonempty $\Omega$, then $\Omega$ is finite. -/
theorem IsInnatelyTransitive.finite_carrier {G Ω : Type*} [Group G] [Finite G] [MulAction G Ω]
    [Nonempty Ω] [h : IsInnatelyTransitive G Ω] : Finite Ω :=
  let ⟨_, hM⟩ := h.exists_isPlinth; hM.finite_carrier

/-- Permutation equivalence preserves innate transitivity. -/
theorem IsPermActionEquiv.isInnatelyTransitive {G₁ Ω₁ G₂ Ω₂ : Type*} [Group G₁] [MulAction G₁ Ω₁]
    [Group G₂] [MulAction G₂ Ω₂] (heq : IsPermActionEquiv G₁ Ω₁ G₂ Ω₂)
    [h : IsInnatelyTransitive G₁ Ω₁] : IsInnatelyTransitive G₂ Ω₂ :=
  let ⟨eG, eΩ, hsmul⟩ := heq; let ⟨M, hM⟩ := h.exists_isPlinth
  ⟨⟨M.map eG.toMonoidHom, hM.map_of_equiv eG eΩ hsmul⟩⟩

/-- Permutationally equivalent actions are simultaneously innately transitive. -/
theorem IsPermActionEquiv.isInnatelyTransitive_iff {G₁ Ω₁ G₂ Ω₂ : Type*} [Group G₁]
    [MulAction G₁ Ω₁] [Group G₂] [MulAction G₂ Ω₂] (heq : IsPermActionEquiv G₁ Ω₁ G₂ Ω₂) :
    IsInnatelyTransitive G₁ Ω₁ ↔ IsInnatelyTransitive G₂ Ω₂ :=
  ⟨fun _ ↦ heq.isInnatelyTransitive, fun _ ↦ heq.symm.isInnatelyTransitive⟩

/-- Every finite faithful quasiprimitive action on a nontrivial carrier is innately transitive. -/
theorem IsQuasiPreprimitive.toIsInnatelyTransitive {G Ω : Type*} [Group G] [Finite G]
    [MulAction G Ω] [FaithfulSMul G Ω] [Nontrivial Ω] [hQ : IsQuasiPreprimitive G Ω] :
    IsInnatelyTransitive G Ω := by
  have hQ' := (isQuasiPreprimitive_iff_nontrivial_and_forall_normal_ne_bot G Ω).mp hQ
  have : Nontrivial G := hQ'.1
  obtain ⟨M, hM, _⟩ :=
    Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot (G := G) (K := ⊤) top_ne_bot
  exact ⟨⟨M, hM, hQ'.2 M hM.normal hM.ne_bot⟩⟩

/-- Every finite faithful primitive action on a nontrivial carrier is innately transitive. -/
theorem IsPreprimitive.toIsInnatelyTransitive {G Ω : Type*} [Group G] [Finite G] [MulAction G Ω]
    [FaithfulSMul G Ω] [Nontrivial Ω] [IsPreprimitive G Ω] : IsInnatelyTransitive G Ω :=
  have := IsPreprimitive.isQuasiPreprimitive (M := G) (α := Ω)
  IsQuasiPreprimitive.toIsInnatelyTransitive

end PlinthAndInnatelyTransitive

/-! ### 2. Centralizer bounds and mutual regularity of plinths -/

section CentralizerAndMutualRegularity
variable {G Ω : Type*} [Group G] [MulAction G Ω]

private lemma eq_of_le_of_isPretransitive_of_isSemiregular [Nonempty Ω] {H C : Subgroup G}
    (hle : H ≤ C) [IsPretransitive H Ω] (hC : IsSemiregular C Ω) : H = C := by
  refine le_antisymm hle fun c hc ↦ ?_
  obtain ⟨ω⟩ := ‹Nonempty Ω›
  obtain ⟨⟨h, hh⟩, hEq⟩ := exists_smul_eq H ω (c • ω)
  have hfix : (⟨h, hle hh⟩⁻¹ * ⟨c, hc⟩ : C) • ω = ω := by
    change (h⁻¹ * c) • ω = ω; rw [mul_smul, inv_smul_eq_iff]; exact hEq.symm
  have h1 : (⟨h, hle hh⟩⁻¹ * ⟨c, hc⟩ : C) = 1 :=
    (isSemiregular_iff_eq_one_of_smul_eq C Ω).mp hC _ ω hfix
  have hce : c = h := (inv_mul_eq_one.mp (congrArg Subtype.val h1 : h⁻¹ * c = 1)).symm
  exact hce ▸ hh

/-- In a faithful action $(G, \Omega)$, $C_G(M)$ acts semiregularly for any plinth $M$. -/
theorem IsPlinth.isSemiregular_centralizer [FaithfulSMul G Ω] {M : Subgroup G} (hM : IsPlinth Ω M) :
    IsSemiregular (Subgroup.centralizer (M : Set G)) Ω :=
  have := hM.2; isSemiregular_centralizer_of_isPretransitive

/-- For finite faithful $G$ on nonempty $\Omega$, any plinth $M$ satisfies
$|C_G(M)| \le |\Omega|$. -/
theorem IsPlinth.natCard_centralizer_le_carrier [Finite G] [FaithfulSMul G Ω] [Nonempty Ω]
    {M : Subgroup G} (hM : IsPlinth Ω M) :
    Nat.card (Subgroup.centralizer (M : Set G)) ≤ Nat.card Ω :=
  have := hM.finite_carrier; hM.isSemiregular_centralizer.natCard_le

/-- For finite $G$ and nonempty $\Omega$, any plinth $M$ satisfies $|\Omega| \le |M|$. -/
theorem IsPlinth.natCard_carrier_le [Finite G] [Nonempty Ω] {M : Subgroup G} (hM : IsPlinth Ω M) :
    Nat.card Ω ≤ Nat.card M :=
  let ⟨ω⟩ := ‹Nonempty Ω›
  Nat.card_le_card_of_surjective (fun m : M ↦ m • ω) (hM.2.exists_smul_eq ω)

/-- For finite faithful $G$ on nonempty $\Omega$, any plinth $M$ satisfies $|C_G(M)| \le |M|$. -/
theorem IsPlinth.natCard_centralizer_le [Finite G] [FaithfulSMul G Ω] [Nonempty Ω] {M : Subgroup G}
    (hM : IsPlinth Ω M) : Nat.card (Subgroup.centralizer (M : Set G)) ≤ Nat.card M :=
  hM.natCard_centralizer_le_carrier.trans hM.natCard_carrier_le

/-- Distinct plinths $M \neq N$ centralize each other: $M \le C_G(N)$. -/
theorem le_centralizer_of_isPlinth_of_ne {M N : Subgroup G} (hM : IsPlinth Ω M) (hN : IsPlinth Ω N)
    (hMN : M ≠ N) : M ≤ Subgroup.centralizer (N : Set G) :=
  hN.1.le_centralizer_of_ne hM.1 hMN.symm

/-- Distinct plinths $M \neq N$ commute elementwise: $[M, N] = \bot$. -/
theorem commutator_eq_bot_of_isPlinth_of_ne {M N : Subgroup G} (hM : IsPlinth Ω M)
    (hN : IsPlinth Ω N) (hMN : M ≠ N) : ⁅M, N⁆ = ⊥ :=
  hM.1.commutator_eq_bot_of_ne hN.1 hMN

/-- In a faithful action on nonempty $\Omega$, distinct plinths $M \neq N$ both act regularly. -/
theorem isRegular_of_isPlinth_of_ne [FaithfulSMul G Ω] [Nonempty Ω] {M N : Subgroup G}
    (hM : IsPlinth Ω M) (hN : IsPlinth Ω N) (hMN : M ≠ N) : IsRegular M Ω ∧ IsRegular N Ω :=
  have := hM.2; have := hN.2
  isRegular_of_isPretransitive_of_le_centralizer (le_centralizer_of_isPlinth_of_ne hN hM hMN.symm)

/-- In a faithful action on nonempty $\Omega$, distinct plinths $M \neq N$ satisfy
$C_G(M) = N$. -/
theorem centralizer_eq_of_isPlinth_of_ne [FaithfulSMul G Ω] [Nonempty Ω] {M N : Subgroup G}
    (hM : IsPlinth Ω M) (hN : IsPlinth Ω N) (hMN : M ≠ N) :
    Subgroup.centralizer (M : Set G) = N :=
  have := hN.2
  (eq_of_le_of_isPretransitive_of_isSemiregular (le_centralizer_of_isPlinth_of_ne hN hM hMN.symm)
    hM.isSemiregular_centralizer).symm

/-- In a faithful action on nonempty $\Omega$, distinct plinths $M \neq N$ satisfy
$|M| = |\Omega|$ and $|N| = |\Omega|$. -/
theorem natCard_eq_of_isPlinth_of_ne [FaithfulSMul G Ω] [Nonempty Ω] {M N : Subgroup G}
    (hM : IsPlinth Ω M) (hN : IsPlinth Ω N) (hMN : M ≠ N) :
    Nat.card M = Nat.card Ω ∧ Nat.card N = Nat.card Ω :=
  let ⟨hRegM, hRegN⟩ := isRegular_of_isPlinth_of_ne hM hN hMN
  ⟨hRegM.natCard_eq, hRegN.natCard_eq⟩

/-- In a faithful action on nonempty $\Omega$, distinct plinths $M \neq N$ are nonabelian. -/
theorem not_isMulCommutative_of_isPlinth_of_ne [FaithfulSMul G Ω] [Nonempty Ω] {M N : Subgroup G}
    (hM : IsPlinth Ω M) (hN : IsPlinth Ω N) (hMN : M ≠ N) : ¬ IsMulCommutative M := fun hC ↦ by
  have hle : M ≤ Subgroup.centralizer (M : Set G) := fun m hm ↦
    Subgroup.mem_centralizer_iff.mpr fun x hx ↦
      congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : M) ⟨m, hm⟩)
  rw [centralizer_eq_of_isPlinth_of_ne hM hN hMN] at hle
  exact hMN ((hN.1.eq_bot_or_eq_self hM.normal hle).resolve_left hM.ne_bot)

/-- In a faithful action on nonempty $\Omega$, distinct plinths $M \neq N$ have trivial center
$Z(M) = \bot$. -/
theorem center_eq_bot_of_isPlinth_of_ne [FaithfulSMul G Ω] [Nonempty Ω] {M N : Subgroup G}
    (hM : IsPlinth Ω M) (hN : IsPlinth Ω N) (hMN : M ≠ N) : Subgroup.center M = ⊥ :=
  (hM.1.isMulCommutative_or_isPerfect_and_center_eq_bot.resolve_left
    (not_isMulCommutative_of_isPlinth_of_ne hM hN hMN)).2

/-- **At-most-two-plinths bound**: in a faithful action on nonempty $\Omega$, if $M \neq N$ are
distinct plinths, then every plinth $K$ equals $M$ or $N$. -/
theorem eq_or_eq_of_isPlinth [FaithfulSMul G Ω] [Nonempty Ω] {M N K : Subgroup G}
    (hM : IsPlinth Ω M) (hN : IsPlinth Ω N) (hMN : M ≠ N) (hK : IsPlinth Ω K) :
    K = M ∨ K = N := by
  by_cases hKM : K = M
  · exact Or.inl hKM
  · exact Or.inr <| (centralizer_eq_of_isPlinth_of_ne hM hK (Ne.symm hKM)).symm.trans
      (centralizer_eq_of_isPlinth_of_ne hM hN hMN)

end CentralizerAndMutualRegularity

/-! ### 3. Structure trichotomy for finite innately transitive actions -/

section StructureTrichotomy
variable {G Ω : Type*} [Group G] [MulAction G Ω]

private lemma exists_isNonabelianSimple_finPi_subgroup [Finite G] {M : Subgroup G}
    (hM : PaperLib.Subgroup.IsMinimalNormal M) (hnc : ¬ IsMulCommutative M) :
    ∃ (k : ℕ) (T : Subgroup M), 1 ≤ k ∧ Group.IsNonabelianSimple T ∧
      Nonempty (M ≃* (Fin k → T)) := by
  have := hM.isCharacteristicallySimple
  obtain ⟨k, T, hk, hSimp, ⟨eM⟩⟩ :=
    Group.IsCharacteristicallySimple.exists_isSimpleGroup_finPi (N := M)
  refine ⟨k, T, hk, ⟨fun hComm ↦ hnc (.of_comm fun x y ↦ eM.injective <| funext fun i ↦ ?_)⟩,
    ⟨eM⟩⟩
  simp only [map_mul, Pi.mul_apply]; exact mul_comm' (eM x i) (eM y i)

/-- **Two-plinth primitivity**: any action $(G, \Omega)$ on a nontrivial carrier $\Omega$ with two
distinct plinths $M \neq N$ is primitive. -/
theorem isPreprimitive_of_isPlinth_of_ne [Nontrivial Ω] {M N : Subgroup G} (hM : IsPlinth Ω M)
    (hN : IsPlinth Ω N) (hMN : M ≠ N) : IsPreprimitive G Ω := by
  obtain ⟨ω₀⟩ := ‹Nontrivial Ω›.to_nonempty
  have htrG : IsPretransitive G Ω := hM.isPretransitive_ambient
  rw [isPreprimitive_iff_isPretransitive_and_isCoatom_stabilizer G ω₀]
  refine ⟨htrG, fun htop ↦ ?_, fun H hlt ↦ ?_⟩
  · obtain ⟨ω₁, hω₁⟩ := exists_ne ω₀; obtain ⟨g, hg⟩ := htrG.exists_smul_eq ω₀ ω₁
    exact hω₁ (hg.symm.trans (htop.symm ▸ Subgroup.mem_top g : g ∈ stabilizer G ω₀))
  · have hle : stabilizer G ω₀ ≤ H := hlt.le
    obtain ⟨h, hhH, hhNot⟩ := IsConcreteLE.exists_of_lt hlt
    let K : Subgroup G := H ⊓ M
    have hK_ne : K ≠ ⊥ := fun hbot ↦ by
      obtain ⟨⟨m, hm⟩, hmEq⟩ := hM.2.exists_smul_eq ω₀ (h • ω₀)
      have hstab : m⁻¹ * h ∈ stabilizer G ω₀ := by
        rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]; exact hmEq.symm
      have hmH : m ∈ H := (show h * (m⁻¹ * h)⁻¹ = m by group) ▸
        H.mul_mem hhH (H.inv_mem (hle hstab))
      have hm1 : m = 1 := Subgroup.mem_bot.mp (hbot ▸ (⟨hmH, hm⟩ : m ∈ K))
      exact hhNot (by rw [mem_stabilizer_iff, ← hmEq]; change m • ω₀ = ω₀; rw [hm1, one_smul])
    have hcent : N ≤ Subgroup.centralizer (M : Set G) :=
      le_centralizer_of_isPlinth_of_ne hN hM hMN.symm
    have hK_norm : K.Normal := ⟨fun x ⟨hxH, hxM⟩ g ↦ by
      obtain ⟨⟨n, hn⟩, hnEq⟩ := hN.2.exists_smul_eq ω₀ (g • ω₀)
      have hs : n⁻¹ * g ∈ stabilizer G ω₀ := by
        rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]; exact hnEq.symm
      set s : G := n⁻¹ * g
      have hyH : s * x * s⁻¹ ∈ H := H.mul_mem (H.mul_mem (hle hs) hxH) (H.inv_mem (hle hs))
      have hyM : s * x * s⁻¹ ∈ M := hM.normal.conj_mem x hxM s
      have hcomm : (s * x * s⁻¹) * n = n * (s * x * s⁻¹) :=
        Subgroup.mem_centralizer_iff.mp (hcent hn) (s * x * s⁻¹) hyM
      have hconj : g * x * g⁻¹ = s * x * s⁻¹ := by
        calc g * x * g⁻¹ = (n * s) * x * (n * s)⁻¹ := by simp [s]
          _ = n * (s * x * s⁻¹) * n⁻¹ := by group
          _ = (s * x * s⁻¹) * n * n⁻¹ := by rw [hcomm]
          _ = s * x * s⁻¹ := by group
      exact hconj ▸ ⟨hyH, hyM⟩⟩
    have hMH : M ≤ H :=
      ((hM.1.eq_bot_or_eq_self hK_norm inf_le_right).resolve_left hK_ne) ▸ inf_le_left
    refine top_unique fun g _ ↦ ?_
    obtain ⟨⟨m, hm⟩, hmEq⟩ := hM.2.exists_smul_eq ω₀ (g • ω₀)
    have hstab : m⁻¹ * g ∈ stabilizer G ω₀ := by
      rw [mem_stabilizer_iff, mul_smul, inv_smul_eq_iff]; exact hmEq.symm
    exact (show m * (m⁻¹ * g) = g by group) ▸ H.mul_mem (hMH hm) (hle hstab)

/-- Any action on a nontrivial carrier possessing two distinct plinths is quasiprimitive. -/
theorem isQuasiPreprimitive_of_isPlinth_of_ne [Nontrivial Ω] {M N : Subgroup G} (hM : IsPlinth Ω M)
    (hN : IsPlinth Ω N) (hMN : M ≠ N) : IsQuasiPreprimitive G Ω :=
  have := isPreprimitive_of_isPlinth_of_ne hM hN hMN; IsPreprimitive.isQuasiPreprimitive

/-- For finite faithful $G$ on nontrivial $\Omega$ with distinct plinths $M \neq N$, every minimal
normal subgroup of $G$ equals $M$ or $N$. -/
theorem eq_or_eq_of_isMinimalNormal_of_isPlinth_of_ne [Finite G] [FaithfulSMul G Ω] [Nontrivial Ω]
    {M N L : Subgroup G} (hM : IsPlinth Ω M) (hN : IsPlinth Ω N) (hMN : M ≠ N)
    (hL : PaperLib.Subgroup.IsMinimalNormal L) : L = M ∨ L = N :=
  have := isQuasiPreprimitive_of_isPlinth_of_ne hM hN hMN
  eq_or_eq_of_isMinimalNormal Ω hM.1 hN.1 hMN hL

/-- For finite faithful $G$ on nontrivial $\Omega$ with distinct plinths $M \neq N$,
$\mathrm{Soc}(G) = M \sqcup N$. -/
theorem socle_eq_sup_of_isPlinth_of_ne [Finite G] [FaithfulSMul G Ω] [Nontrivial Ω]
    {M N : Subgroup G} (hM : IsPlinth Ω M) (hN : IsPlinth Ω N) (hMN : M ≠ N) :
    Subgroup.socle G = M ⊔ N :=
  have := isQuasiPreprimitive_of_isPlinth_of_ne hM hN hMN
  socle_eq_sup_of_isMinimalNormal_of_ne Ω hM.1 hN.1 hMN

/-- For finite faithful $G$ on nontrivial $\Omega$ with distinct plinths $M \neq N$,
$\mathrm{Soc}(G) \simeq^* M \times N$. -/
theorem nonempty_prodMulEquiv_socle_of_isPlinth_of_ne [Finite G] [FaithfulSMul G Ω] [Nontrivial Ω]
    {M N : Subgroup G} (hM : IsPlinth Ω M) (hN : IsPlinth Ω N) (hMN : M ≠ N) :
    Nonempty ((M × N) ≃* Subgroup.socle G) :=
  have := isQuasiPreprimitive_of_isPlinth_of_ne hM hN hMN; ⟨prodMulEquivSocle Ω hM.1 hN.1 hMN⟩

/-- For finite faithful $G$ on nontrivial $\Omega$, distinct plinths $M \neq N$ are both isomorphic
to $\mathrm{Fin}\,k \to T$ ($k \ge 1$) for a nonabelian simple subgroup $T \le M$, with
$|\Omega| = |T|^k$. -/
theorem exists_isNonabelianSimple_finPi_of_isPlinth_of_ne [Finite G] [FaithfulSMul G Ω]
    [Nontrivial Ω] {M N : Subgroup G} (hM : IsPlinth Ω M) (hN : IsPlinth Ω N) (hMN : M ≠ N) :
    ∃ (k : ℕ) (T : Subgroup M), 1 ≤ k ∧ Group.IsNonabelianSimple T ∧
      Nonempty (M ≃* (Fin k → T)) ∧ Nonempty (N ≃* (Fin k → T)) ∧
      Nat.card Ω = (Nat.card T) ^ k := by
  have := isQuasiPreprimitive_of_isPlinth_of_ne hM hN hMN
  obtain ⟨k, T, hk, hT, ⟨eM⟩⟩ :=
    exists_isNonabelianSimple_finPi_subgroup hM.1 (not_isMulCommutative_of_isPlinth_of_ne hM hN hMN)
  obtain ⟨ω₀⟩ := ‹Nontrivial Ω›.to_nonempty
  let eMN : M ≃* N := minNormalMulEquiv hM.1 hN.1 hMN ω₀
  have hcard : Nat.card Ω = (Nat.card T) ^ k := by
    rw [← (natCard_eq_of_isPlinth_of_ne hM hN hMN).1, Nat.card_congr eM.toEquiv, Nat.card_fun,
      Nat.card_fin]
  exact ⟨k, T, hk, hT, ⟨eM⟩, ⟨eMN.symm.trans eM⟩, hcard⟩

/-- **Two distinct plinths theorem**: for finite faithful $G$ on nontrivial $\Omega$, distinct
plinths $M \neq N$ force primitivity, mutual regularity and centralization, noncommutativity,
$\mathrm{Soc}(G) = M \sqcup N \simeq^* M \times N$, and $M \simeq^* N \simeq^* (\mathrm{Fin}\,k \to
T)$ ($k \ge 1$, $T \le M$ nonabelian simple) with $|\Omega| = |T|^k$. -/
theorem two_plinths_structure [Finite G] [FaithfulSMul G Ω] [Nontrivial Ω] {M N : Subgroup G}
    (hM : IsPlinth Ω M) (hN : IsPlinth Ω N) (hMN : M ≠ N) :
    IsPreprimitive G Ω ∧ IsQuasiPreprimitive G Ω ∧ IsRegular M Ω ∧ IsRegular N Ω ∧
      Subgroup.centralizer (M : Set G) = N ∧ Subgroup.centralizer (N : Set G) = M ∧
      ¬ IsMulCommutative M ∧ Subgroup.center M = ⊥ ∧
      (∀ L : Subgroup G, PaperLib.Subgroup.IsMinimalNormal L → L = M ∨ L = N) ∧
      Subgroup.socle G = M ⊔ N ∧ Nonempty ((M × N) ≃* Subgroup.socle G) ∧
      ∃ (k : ℕ) (T : Subgroup M), 1 ≤ k ∧ Group.IsNonabelianSimple T ∧
        Nonempty (M ≃* (Fin k → T)) ∧ Nonempty (N ≃* (Fin k → T)) ∧
        Nat.card Ω = (Nat.card T) ^ k := by
  have hReg := isRegular_of_isPlinth_of_ne hM hN hMN
  exact ⟨isPreprimitive_of_isPlinth_of_ne hM hN hMN,
    isQuasiPreprimitive_of_isPlinth_of_ne hM hN hMN, hReg.1, hReg.2,
    centralizer_eq_of_isPlinth_of_ne hM hN hMN, centralizer_eq_of_isPlinth_of_ne hN hM hMN.symm,
    not_isMulCommutative_of_isPlinth_of_ne hM hN hMN, center_eq_bot_of_isPlinth_of_ne hM hN hMN,
    fun L hL ↦ eq_or_eq_of_isMinimalNormal_of_isPlinth_of_ne hM hN hMN hL,
    socle_eq_sup_of_isPlinth_of_ne hM hN hMN,
    nonempty_prodMulEquiv_socle_of_isPlinth_of_ne hM hN hMN,
    exists_isNonabelianSimple_finPi_of_isPlinth_of_ne hM hN hMN⟩

/-- Any abelian plinth $M$ of a faithful action on nonempty $\Omega$ acts regularly on $\Omega$. -/
theorem IsPlinth.isRegular_of_isMulCommutative [FaithfulSMul G Ω] [Nonempty Ω] {M : Subgroup G}
    (hM : IsPlinth Ω M) [IsMulCommutative M] : IsRegular M Ω :=
  have := hM.2; isRegular_of_isPretransitive_of_isMulCommutative

/-- Any abelian plinth $M$ of a faithful action on nonempty $\Omega$ is self-centralizing:
$C_G(M) = M$. -/
theorem IsPlinth.centralizer_eq_self_of_isMulCommutative [FaithfulSMul G Ω] [Nonempty Ω]
    {M : Subgroup G} (hM : IsPlinth Ω M) [IsMulCommutative M] :
    Subgroup.centralizer (M : Set G) = M := by
  have := hM.2
  have hle : M ≤ Subgroup.centralizer (M : Set G) := fun m hm ↦
    Subgroup.mem_centralizer_iff.mpr fun x hx ↦
      congrArg Subtype.val (mul_comm' (⟨x, hx⟩ : M) ⟨m, hm⟩)
  exact (eq_of_le_of_isPretransitive_of_isSemiregular hle hM.isSemiregular_centralizer).symm

/-- Every nontrivial normal subgroup $K \trianglelefteq G$ contains any abelian plinth $M$ of a
faithful action on nonempty $\Omega$. -/
theorem IsPlinth.le_of_normal_of_ne_bot_of_isMulCommutative [FaithfulSMul G Ω] [Nonempty Ω]
    {M : Subgroup G} (hM : IsPlinth Ω M) [IsMulCommutative M] {K : Subgroup G} (hK : K.Normal)
    (hKne : K ≠ ⊥) : M ≤ K := by
  by_contra hnot; have := hM.normal
  have hinf : M ⊓ K = ⊥ :=
    (hM.1.eq_bot_or_eq_self (Subgroup.normal_inf_normal M K) inf_le_left).resolve_right
      fun hEq ↦ hnot (inf_eq_left.mp hEq)
  have hKle : K ≤ M := hM.centralizer_eq_self_of_isMulCommutative ▸
    Subgroup.commutator_eq_bot_iff_le_centralizer.mp (le_bot_iff.mp <| (inf_comm K M ▸ hinf) ▸
      le_inf (Subgroup.commutator_le_left K M) (Subgroup.commutator_le_right K M))
  exact hKne ((inf_eq_right.mpr hKle).symm.trans hinf)

/-- An abelian plinth $M$ of a faithful action on nonempty $\Omega$ is the unique minimal normal
subgroup of $G$. -/
theorem IsPlinth.eq_of_isMinimalNormal_of_isMulCommutative [FaithfulSMul G Ω] [Nonempty Ω]
    {M : Subgroup G} (hM : IsPlinth Ω M) [IsMulCommutative M] {K : Subgroup G}
    (hK : PaperLib.Subgroup.IsMinimalNormal K) : K = M :=
  (hK.eq_bot_or_eq_self hM.normal
    (hM.le_of_normal_of_ne_bot_of_isMulCommutative hK.normal hK.ne_bot)).resolve_left hM.ne_bot
    |>.symm

/-- An abelian plinth $M$ of a faithful action on nonempty $\Omega$ equals $\mathrm{Soc}(G)$. -/
theorem IsPlinth.socle_eq_of_isMulCommutative [FaithfulSMul G Ω] [Nonempty Ω] {M : Subgroup G}
    (hM : IsPlinth Ω M) [IsMulCommutative M] : Subgroup.socle G = M :=
  le_antisymm
    (Subgroup.socle_le_iff.mpr fun _ hK ↦ (hM.eq_of_isMinimalNormal_of_isMulCommutative hK).le)
    hM.le_socle

/-- In a faithful action on nontrivial $\Omega$, existence of an abelian plinth forces $(G, \Omega)$
to be quasiprimitive. -/
theorem IsPlinth.isQuasiPreprimitive_of_isMulCommutative [FaithfulSMul G Ω] [Nontrivial Ω]
    {M : Subgroup G} (hM : IsPlinth Ω M) [IsMulCommutative M] : IsQuasiPreprimitive G Ω := by
  rw [isQuasiPreprimitive_iff_nontrivial_and_forall_normal_ne_bot]
  refine ⟨?_, fun K hKn hKne ↦ ?_⟩
  · obtain ⟨x, y, hxy⟩ := ((Subgroup.nontrivial_iff_ne_bot M).mpr hM.ne_bot).exists_pair_ne
    exact ⟨x.1, y.1, fun hEq ↦ hxy (Subtype.ext hEq)⟩
  · have hMK : M ≤ K := hM.le_of_normal_of_ne_bot_of_isMulCommutative hKn hKne
    exact ⟨fun x y ↦ let ⟨m, hm⟩ := hM.2.exists_smul_eq x y; ⟨⟨m.1, hMK m.2⟩, hm⟩⟩

/-- For finite faithful $G$ on nonempty $\Omega$, any abelian plinth $M$ is elementary abelian of
prime-power order $|\Omega| = p^d$. -/
theorem IsPlinth.exists_elementaryAbelian_of_isMulCommutative [Finite G] [FaithfulSMul G Ω]
    [Nonempty Ω] {M : Subgroup G} (hM : IsPlinth Ω M) [IsMulCommutative M] :
    ∃ p d : ℕ, p.Prime ∧ 1 ≤ d ∧ Nonempty (M ≃* (Fin d → Multiplicative (ZMod p))) ∧
      Nat.card Ω = p ^ d := by
  obtain ⟨p, d, hp, hd, ⟨e⟩⟩ :=
    Subgroup.exists_elementaryAbelian_of_isMinimalNormal_of_isMulCommutative hM.1
  have : NeZero p := ⟨hp.ne_zero⟩
  have hcard : Nat.card Ω = p ^ d := by
    rw [← hM.isRegular_of_isMulCommutative.natCard_eq, Nat.card_congr e.toEquiv, Nat.card_fun,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, Nat.card_fin]
  exact ⟨p, d, hp, hd, ⟨e⟩, hcard⟩

/-- For finite faithful $G$ on nontrivial $\Omega$, existence of an abelian plinth forces
$(G, \Omega)$ to be of holomorph affine type `MulAction.IsHolomorphAffine`. -/
theorem IsPlinth.isHolomorphAffine_of_isMulCommutative [Finite G] [FaithfulSMul G Ω] [Nontrivial Ω]
    {M : Subgroup G} (hM : IsPlinth Ω M) [IsMulCommutative M] : IsHolomorphAffine G Ω := by
  have := hM.isQuasiPreprimitive_of_isMulCommutative
  have hSoc : Subgroup.socle G = M := hM.socle_eq_of_isMulCommutative
  obtain ⟨p, d, hp, hd, ⟨e⟩, hcard⟩ := hM.exists_elementaryAbelian_of_isMulCommutative
  exact PraegerSocle.isHolomorphAffine_of_comm_socle (hSoc ▸ hM.1)
    (hSoc ▸ hM.isRegular_of_isMulCommutative) hp hd ((MulEquiv.subgroupCongr hSoc).trans e) hcard

/-- For finite faithful $G$ on nontrivial $\Omega$, existence of an abelian plinth forces
$(G, \Omega)$ to be primitive. -/
theorem IsPlinth.isPreprimitive_of_isMulCommutative [Finite G] [FaithfulSMul G Ω] [Nontrivial Ω]
    {M : Subgroup G} (hM : IsPlinth Ω M) [IsMulCommutative M] : IsPreprimitive G Ω :=
  SimpleGraph.isPreprimitive_of_isHolomorphAffine hM.isHolomorphAffine_of_isMulCommutative

/-- **Abelian plinth theorem**: for finite faithful $G$ on nontrivial $\Omega$, an abelian plinth
$M$ is regular, self-centralizing, and the unique minimal normal subgroup ($\mathrm{Soc}(G) = M$),
and $(G, \Omega)$ is quasiprimitive, holomorph affine, and primitive of degree $|\Omega| = p^d$. -/
theorem abelian_plinth_structure [Finite G] [FaithfulSMul G Ω] [Nontrivial Ω] {M : Subgroup G}
    (hM : IsPlinth Ω M) [IsMulCommutative M] :
    IsRegular M Ω ∧ Subgroup.centralizer (M : Set G) = M ∧
      (∀ K : Subgroup G, PaperLib.Subgroup.IsMinimalNormal K → K = M) ∧ Subgroup.socle G = M ∧
      IsQuasiPreprimitive G Ω ∧ IsHolomorphAffine G Ω ∧ IsPreprimitive G Ω ∧
      ∃ p d : ℕ, p.Prime ∧ 1 ≤ d ∧ Nonempty (M ≃* (Fin d → Multiplicative (ZMod p))) ∧
        Nat.card Ω = p ^ d :=
  ⟨hM.isRegular_of_isMulCommutative, hM.centralizer_eq_self_of_isMulCommutative,
    fun _ hK ↦ hM.eq_of_isMinimalNormal_of_isMulCommutative hK, hM.socle_eq_of_isMulCommutative,
    hM.isQuasiPreprimitive_of_isMulCommutative, hM.isHolomorphAffine_of_isMulCommutative,
    hM.isPreprimitive_of_isMulCommutative, hM.exists_elementaryAbelian_of_isMulCommutative⟩

/-- **Structure trichotomy for finite faithful innately transitive actions**: on nontrivial
$\Omega$, every finite faithful innately transitive action $(G, \Omega)$ satisfies one of three
regimes: (1) unique abelian plinth (primitive holomorph affine, $|\Omega| = p^d$), (2) unique
nonabelian plinth $M \simeq^* (\mathrm{Fin}\,k \to T)$, or (3) two distinct regular nonabelian
plinths $M \neq N$ (primitive, $\mathrm{Soc}(G) = M \sqcup N \simeq^* M \times N$,
$M \simeq^* N \simeq^* (\mathrm{Fin}\,k \to T)$, $|\Omega| = |T|^k$). -/
theorem innatelyTransitive_trichotomy [Finite G] [FaithfulSMul G Ω] [Nontrivial Ω]
    [hIT : IsInnatelyTransitive G Ω] :
    (∃ M : Subgroup G, IsPlinth Ω M ∧ (∀ P : Subgroup G, IsPlinth Ω P → P = M) ∧
        IsMulCommutative M ∧ IsRegular M Ω ∧ Subgroup.socle G = M ∧
        IsPreprimitive G Ω ∧ IsHolomorphAffine G Ω ∧
        ∃ p d : ℕ, p.Prime ∧ 1 ≤ d ∧
          Nonempty (M ≃* (Fin d → Multiplicative (ZMod p))) ∧ Nat.card Ω = p ^ d) ∨
      (∃ M : Subgroup G, IsPlinth Ω M ∧ (∀ P : Subgroup G, IsPlinth Ω P → P = M) ∧
        ¬ IsMulCommutative M ∧ Subgroup.center M = ⊥ ∧
        ∃ (k : ℕ) (T : Subgroup M), 1 ≤ k ∧ Group.IsNonabelianSimple T ∧
          Nonempty (M ≃* (Fin k → T))) ∨
      (∃ M N : Subgroup G, IsPlinth Ω M ∧ IsPlinth Ω N ∧ M ≠ N ∧
        (∀ P : Subgroup G, IsPlinth Ω P → P = M ∨ P = N) ∧
        IsRegular M Ω ∧ IsRegular N Ω ∧
        Subgroup.centralizer (M : Set G) = N ∧ Subgroup.centralizer (N : Set G) = M ∧
        ¬ IsMulCommutative M ∧ Subgroup.center M = ⊥ ∧
        IsPreprimitive G Ω ∧ Subgroup.socle G = M ⊔ N ∧
        Nonempty ((M × N) ≃* Subgroup.socle G) ∧
        ∃ (k : ℕ) (T : Subgroup M), 1 ≤ k ∧ Group.IsNonabelianSimple T ∧
          Nonempty (M ≃* (Fin k → T)) ∧ Nonempty (N ≃* (Fin k → T)) ∧
          Nat.card Ω = (Nat.card T) ^ k) := by
  obtain ⟨M, hM⟩ := hIT.exists_isPlinth
  by_cases huniq : ∀ P : Subgroup G, IsPlinth Ω P → P = M
  · by_cases hcomm : IsMulCommutative M
    · have hstr := abelian_plinth_structure hM
      exact Or.inl ⟨M, hM, huniq, hcomm, hstr.1, hstr.2.2.2.1, hstr.2.2.2.2.2.2.1,
        hstr.2.2.2.2.2.1, hstr.2.2.2.2.2.2.2⟩
    · have hZ : Subgroup.center M = ⊥ :=
        (hM.1.isMulCommutative_or_isPerfect_and_center_eq_bot.resolve_left hcomm).2
      exact Or.inr <| Or.inl ⟨M, hM, huniq, hcomm, hZ,
        exists_isNonabelianSimple_finPi_subgroup hM.1 hcomm⟩
  · push Not at huniq; obtain ⟨N, hN, hNM⟩ := huniq; have hMN : M ≠ N := Ne.symm hNM
    have hstr := two_plinths_structure hM hN hMN
    exact Or.inr <| Or.inr ⟨M, N, hM, hN, hMN, fun P hP ↦ eq_or_eq_of_isPlinth hM hN hMN hP,
      hstr.2.2.1, hstr.2.2.2.1, hstr.2.2.2.2.1, hstr.2.2.2.2.2.1, hstr.2.2.2.2.2.2.1,
      hstr.2.2.2.2.2.2.2.1, hstr.1, hstr.2.2.2.2.2.2.2.2.2.1, hstr.2.2.2.2.2.2.2.2.2.2.1,
      hstr.2.2.2.2.2.2.2.2.2.2.2⟩

/-- **Pairwise mutual exclusivity** of the three regimes in `innatelyTransitive_trichotomy`. -/
theorem innatelyTransitive_trichotomy_exclusive :
    ¬ ((∃ M : Subgroup G, IsPlinth Ω M ∧ (∀ P : Subgroup G, IsPlinth Ω P → P = M) ∧
          IsMulCommutative M) ∧
        (∃ M : Subgroup G, IsPlinth Ω M ∧ (∀ P : Subgroup G, IsPlinth Ω P → P = M) ∧
          ¬ IsMulCommutative M)) ∧
      ¬ ((∃ M : Subgroup G, IsPlinth Ω M ∧ (∀ P : Subgroup G, IsPlinth Ω P → P = M) ∧
            IsMulCommutative M) ∧
          (∃ M N : Subgroup G, IsPlinth Ω M ∧ IsPlinth Ω N ∧ M ≠ N)) ∧
      ¬ ((∃ M : Subgroup G, IsPlinth Ω M ∧ (∀ P : Subgroup G, IsPlinth Ω P → P = M) ∧
            ¬ IsMulCommutative M) ∧
          (∃ M N : Subgroup G, IsPlinth Ω M ∧ IsPlinth Ω N ∧ M ≠ N)) :=
  ⟨fun ⟨⟨_, _, huniq, hC⟩, ⟨N, hN, _, hNC⟩⟩ ↦ hNC (huniq N hN ▸ hC),
    fun ⟨⟨_, _, huniq, _⟩, ⟨A, B, hA, hB, hAB⟩⟩ ↦ hAB ((huniq A hA).trans (huniq B hB).symm),
    fun ⟨⟨_, _, huniq, _⟩, ⟨A, B, hA, hB, hAB⟩⟩ ↦ hAB ((huniq A hA).trans (huniq B hB).symm)⟩

end StructureTrichotomy

end MulAction

/-! ### 4. Chief factors and plinth containment -/

namespace Subgroup

section ChiefFactors
variable {G : Type*} [Group G]

/-- A pair $(L, K)$ of subgroups of $G$ defines a *chief factor* $K / L$ of $G$ if $L, K
\trianglelefteq G$ with $L < K$ and no normal subgroup of $G$ lies strictly between $L$ and $K$. -/
def IsChiefFactor (L K : Subgroup G) : Prop :=
  L.Normal ∧ K.Normal ∧ L < K ∧
    ∀ N : Subgroup G, N.Normal → L ≤ N → N ≤ K → N = L ∨ N = K

/-- Definitional equality unfolding `Subgroup.IsChiefFactor`. -/
theorem isChiefFactor_def (L K : Subgroup G) :
    IsChiefFactor L K =
      (L.Normal ∧ K.Normal ∧ L < K ∧
        ∀ N : Subgroup G, N.Normal → L ≤ N → N ≤ K → N = L ∨ N = K) := rfl

/-- Characterization of `Subgroup.IsChiefFactor L K`. -/
@[simp, grind =] lemma isChiefFactor_iff {L K : Subgroup G} :
    IsChiefFactor L K ↔
      L.Normal ∧ K.Normal ∧ L < K ∧
        ∀ N : Subgroup G, N.Normal → L ≤ N → N ≤ K → N = L ∨ N = K := Iff.rfl

/-- Normality of the bottom subgroup $L$ in a chief factor $K / L$. -/
theorem IsChiefFactor.normal_left {L K : Subgroup G} (h : IsChiefFactor L K) : L.Normal := h.1

/-- Normality of the top subgroup $K$ in a chief factor $K / L$. -/
theorem IsChiefFactor.normal_right {L K : Subgroup G} (h : IsChiefFactor L K) : K.Normal := h.2.1

/-- Strict inclusion $L < K$ in a chief factor $K / L$. -/
theorem IsChiefFactor.lt {L K : Subgroup G} (h : IsChiefFactor L K) : L < K := h.2.2.1

/-- Inclusion $L \le K$ in a chief factor $K / L$. -/
theorem IsChiefFactor.le {L K : Subgroup G} (h : IsChiefFactor L K) : L ≤ K := h.2.2.1.le

/-- Any normal subgroup between $L$ and $K$ in a chief factor $K / L$ equals $L$ or $K$. -/
theorem IsChiefFactor.eq_left_or_eq_right {L K N : Subgroup G} (h : IsChiefFactor L K)
    (hN : N.Normal) (hLN : L ≤ N) (hNK : N ≤ K) : N = L ∨ N = K := h.2.2.2 N hN hLN hNK

/-- $(\bot, K)$ is a chief factor of $G$ if and only if $K$ is a minimal normal subgroup of $G$. -/
@[grind =] theorem isChiefFactor_bot_iff_isMinimalNormal {K : Subgroup G} :
    IsChiefFactor (⊥ : Subgroup G) K ↔ PaperLib.Subgroup.IsMinimalNormal K := by
  rw [isChiefFactor_iff, PaperLib.Subgroup.isMinimalNormal_def]
  exact ⟨fun ⟨_, hK, hlt, hmin⟩ ↦ ⟨hK, hlt.ne', fun N hN hNK ↦ hmin N hN bot_le hNK⟩,
    fun ⟨hK, hne, hmin⟩ ↦ ⟨inferInstance, hK, bot_lt_iff_ne_bot.mpr hne,
      fun N hN _ hNK ↦ hmin N hN hNK⟩⟩

/-- For bundled normal subgroups $L, K \in \mathrm{PaperLib.NormalSubgroup}(G)$,
`Subgroup.IsChiefFactor` coincides with `PaperLib.NormalSubgroup.IsChiefStep`. -/
theorem isChiefFactor_iff_isChiefStep {L K : PaperLib.NormalSubgroup G} :
    IsChiefFactor L.toSubgroup K.toSubgroup ↔ PaperLib.NormalSubgroup.IsChiefStep L K := by
  rw [isChiefFactor_iff, PaperLib.NormalSubgroup.isChiefStep_iff, CovBy]
  refine ⟨fun ⟨_, _, hlt, hmin⟩ ↦ ⟨hlt, fun N hLN hNK ↦ ?_⟩,
    fun ⟨hlt, hcov⟩ ↦ ⟨L.isNormal', K.isNormal', hlt, fun N hN hLN hNK ↦ ?_⟩⟩
  · rcases hmin N.toSubgroup N.isNormal' hLN.le hNK.le with hEq | hEq
    · exact hLN.ne' (PaperLib.NormalSubgroup.toSubgroup_injective hEq)
    · exact hNK.ne (PaperLib.NormalSubgroup.toSubgroup_injective hEq)
  · rcases eq_or_lt_of_le hLN with rfl | hltL
    · exact Or.inl rfl
    · rcases eq_or_lt_of_le hNK with rfl | hltK
      · exact Or.inr rfl
      · exact False.elim (hcov (c := ⟨N, hN⟩) hltL hltK)

/-- For normal $L \trianglelefteq G$ with $L \le K$, $(L, K)$ is a chief factor of $G$ if and only
if $K / L$ (the image of $K$ in $G / L$) is a minimal normal subgroup of $G / L$. -/
theorem isChiefFactor_iff_isMinimalNormal_map {L K : Subgroup G} [hL : L.Normal] (hLK : L ≤ K) :
    IsChiefFactor L K ↔ PaperLib.Subgroup.IsMinimalNormal (K.map (QuotientGroup.mk' L)) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let L' : PaperLib.NormalSubgroup G := ⟨L, hL⟩
    let K' : PaperLib.NormalSubgroup G := ⟨K, h.normal_right⟩
    exact (PaperLib.NormalSubgroup.isChiefStep_iff_isMinimalNormal_map (M := L') (N := K') hLK).mp
      (isChiefFactor_iff_isChiefStep.mp h)
  · have hKeq : K = (K.map (QuotientGroup.mk' L)).comap (QuotientGroup.mk' L) := by
      rw [QuotientGroup.comap_map_mk', sup_eq_right.mpr hLK]
    let L' : PaperLib.NormalSubgroup G := ⟨L, hL⟩
    let K' : PaperLib.NormalSubgroup G := ⟨K, hKeq ▸ h.normal.comap _⟩
    exact isChiefFactor_iff_isChiefStep.mpr
      ((PaperLib.NormalSubgroup.isChiefStep_iff_isMinimalNormal_map (M := L') (N := K') hLK).mpr h)

/-- **Surjective pushforward of chief factors**: under a surjective homomorphism
$f \colon G \to^* H$, any chief factor $K / L$ of $G$ either collapses ($f(K) = f(L)$) or maps to
an isomorphic chief factor $f(K) / f(L)$ of $H$ with $K / L \simeq^* f(K) / f(L)$. -/
theorem IsChiefFactor.map_surjective {H : Type*} [Group H] (f : G →* H)
    (hf : Function.Surjective f) {L K : Subgroup G} (hLK : IsChiefFactor L K) :
    K.map f = L.map f ∨
      (IsChiefFactor (L.map f) (K.map f) ∧
        let _ : L.Normal := hLK.normal_left
        let _ : (L.map f).Normal := Subgroup.Normal.map hLK.normal_left f hf
        Nonempty ((↥K ⧸ L.subgroupOf K) ≃*
          (↥(K.map f) ⧸ (L.map f).subgroupOf (K.map f)))) := by
  have := hLK.normal_left; have := hLK.normal_right; have hLKle : L ≤ K := hLK.le
  have hSupNorm : (L ⊔ f.ker).Normal := Subgroup.sup_normal L f.ker
  have hMnorm : (K ⊓ (L ⊔ f.ker)).Normal := Subgroup.normal_inf_normal K (L ⊔ f.ker)
  rcases hLK.eq_left_or_eq_right hMnorm (le_inf hLKle le_sup_left) inf_le_left with hEqL | hEqK
  · right
    have hLmapNorm : (L.map f).Normal := Subgroup.Normal.map hLK.normal_left f hf
    have hmapLt : L.map f < K.map f := lt_of_le_of_ne (Subgroup.map_mono hLKle) fun hEq ↦
      hLK.lt.ne <| hEqL.symm.trans (inf_eq_left.mpr <| by
        calc K ≤ (K.map f).comap f := Subgroup.le_comap_map f K
          _ = (L.map f).comap f := by rw [hEq]
          _ = L ⊔ f.ker := by rw [Subgroup.comap_map_eq, sup_comm])
    have hcf : IsChiefFactor (L.map f) (K.map f) := by
      refine ⟨hLmapNorm, Subgroup.Normal.map hLK.normal_right f hf,
        hmapLt, fun N' hN' hLN' hN'K ↦ ?_⟩
      let N : Subgroup G := K ⊓ N'.comap f
      have : (N'.comap f).Normal := hN'.comap f
      have hNmap : N.map f = N' := le_antisymm
        (Subgroup.map_le_iff_le_comap.mpr inf_le_right) fun y hy ↦ by
          obtain ⟨k, hkK, rfl⟩ := hN'K hy; exact Subgroup.mem_map_of_mem f ⟨hkK, hy⟩
      rcases hLK.eq_left_or_eq_right (Subgroup.normal_inf_normal K (N'.comap f))
        (le_inf hLKle ((Subgroup.le_comap_map f L).trans (Subgroup.comap_mono hLN'))) inf_le_left
        with hNL | hNK
      · left; rw [← hNmap]; exact congrArg (Subgroup.map f) hNL
      · right; rw [← hNmap]; exact congrArg (Subgroup.map f) hNK
    let fK : ↥K →* ↥(K.map f) := (f.comp K.subtype).codRestrict (K.map f) fun x ↦
      Subgroup.mem_map_of_mem f x.2
    let φ : ↥K →* ↥(K.map f) ⧸ (L.map f).subgroupOf (K.map f) :=
      (QuotientGroup.mk' ((L.map f).subgroupOf (K.map f))).comp fK
    have hφ_surj : Function.Surjective φ := (QuotientGroup.mk'_surjective _).comp fun ⟨_, hy⟩ ↦
      let ⟨k, hkK, hkEq⟩ := hy; ⟨⟨k, hkK⟩, Subtype.ext hkEq⟩
    have hφ_ker : φ.ker = L.subgroupOf K := by
      ext ⟨k, hkK⟩
      simp only [MonoidHom.mem_ker, φ, fK, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf, MonoidHom.codRestrict_apply,
        Subgroup.coe_subtype]
      refine ⟨fun hmem ↦ ?_, fun hkL ↦ Subgroup.mem_map_of_mem f hkL⟩
      have hkIn : k ∈ L ⊔ f.ker := by
        have h1 : k ∈ (L.map f).comap f := hmem
        rw [Subgroup.comap_map_eq] at h1
        exact sup_comm f.ker L ▸ h1
      exact hEqL ▸ (⟨hkK, hkIn⟩ : k ∈ K ⊓ (L ⊔ f.ker))
    exact ⟨hcf, ⟨(QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj)⟩⟩
  · left
    refine le_antisymm ?_ (Subgroup.map_mono hLKle)
    calc K.map f ≤ (L ⊔ f.ker).map f := Subgroup.map_mono (inf_eq_left.mp hEqK)
      _ = L.map f ⊔ f.ker.map f := Subgroup.map_sup L f.ker f
      _ = L.map f := by
        have hker : f.ker.map f = ⊥ :=
          eq_bot_iff.mpr fun _ ⟨x, hx, hEq⟩ ↦ Subgroup.mem_bot.mpr (hEq ▸ hx)
        rw [hker, sup_bot_eq]

end ChiefFactors

end Subgroup

namespace MulAction

section ChiefFactorPlinthContainment
variable {G Ω : Type*} [Group G] [Finite G] [MulAction G Ω] [FaithfulSMul G Ω] [Nonempty Ω]

omit [FaithfulSMul G Ω] in
private lemma isPretransitive_of_isSemiregular_of_natCard_eq {K : Subgroup G}
    (hsemi : IsSemiregular K Ω) (_ : Finite Ω) (hcard : Nat.card K = Nat.card Ω) :
    IsPretransitive K Ω := by
  obtain ⟨ω₀⟩ := ‹Nonempty Ω›
  let _ : Fintype K := Fintype.ofFinite K; let _ : Fintype Ω := Fintype.ofFinite Ω
  have hsurj : Function.Surjective (fun k : K ↦ k • ω₀) :=
    ((Fintype.bijective_iff_injective_and_card (fun k : K ↦ k • ω₀)).mpr
      ⟨hsemi.smul_left_injective ω₀, by simpa only [Nat.card_eq_fintype_card] using hcard⟩).2
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨k₁, hk₁⟩ := hsurj x; obtain ⟨k₂, hk₂⟩ := hsurj y
  refine ⟨k₂ * k₁⁻¹, ?_⟩
  rw [mul_smul]; change k₂ • k₁⁻¹ • x = y; rw [← hk₁]; change k₂ • k₁⁻¹ • k₁ • ω₀ = y
  rw [inv_smul_smul]; exact hk₂

/-- **Chief-factor plinth containment (sharp form)**: for finite faithful $G$ on nonempty $\Omega$,
if $M$ is a plinth and $K / L$ is a chief factor of $G$ with $|M| \le |K / L|$, then either
$M \le K$, or $L = \bot$ and $K = C_G(M)$ is a second plinth distinct from $M$. -/
theorem le_or_eq_centralizer_of_isChiefFactor_of_card_le {M L K : Subgroup G} (hM : IsPlinth Ω M)
    (hLK : Subgroup.IsChiefFactor L K)
    (hcard : let _ : L.Normal := hLK.normal_left
      Nat.card M ≤ Nat.card (↥K ⧸ L.subgroupOf K)) :
    M ≤ K ∨ (L = ⊥ ∧ K = Subgroup.centralizer (M : Set G) ∧ IsPlinth Ω K ∧ K ≠ M) := by
  have := hLK.normal_left
  by_cases hMK : M ≤ K
  · exact Or.inl hMK
  · right; have := hLK.normal_right; have := hM.normal
    have hinf : K ⊓ M = ⊥ :=
      (hM.1.eq_bot_or_eq_self (Subgroup.normal_inf_normal K M) inf_le_right).resolve_right
        fun hEq ↦ hMK (inf_eq_right.mp hEq)
    have hKcent : K ≤ Subgroup.centralizer (M : Set G) :=
      Subgroup.commutator_eq_bot_iff_le_centralizer.mp <| le_bot_iff.mp <| hinf ▸
        le_inf (Subgroup.commutator_le_left K M) (Subgroup.commutator_le_right K M)
    have hLag : Nat.card (L.subgroupOf K) * Nat.card (↥K ⧸ L.subgroupOf K) = Nat.card K := by
      have h := Subgroup.card_mul_index (L.subgroupOf K); rwa [Subgroup.index_eq_card] at h
    have hQ_le_K : Nat.card (↥K ⧸ L.subgroupOf K) ≤ Nat.card K :=
      hLag ▸ Nat.le_mul_of_pos_left _ Nat.card_pos
    have hK_le_C : Nat.card K ≤ Nat.card (Subgroup.centralizer (M : Set G)) :=
      Nat.card_le_card_of_injective (Subgroup.inclusion hKcent)
        (Subgroup.inclusion_injective hKcent)
    have hC_le_Ω := hM.natCard_centralizer_le_carrier
    have hΩ_le_M := hM.natCard_carrier_le
    have hQ_eq_K : Nat.card (↥K ⧸ L.subgroupOf K) = Nat.card K := by omega
    have hK_eq_C : Nat.card K = Nat.card (Subgroup.centralizer (M : Set G)) := by omega
    have hK_eq_Ω : Nat.card K = Nat.card Ω := by omega
    have hLsub_bot : L.subgroupOf K = ⊥ := (Subgroup.eq_bot_iff_card _).mpr <|
      Nat.eq_of_mul_eq_mul_right Nat.card_pos ((hQ_eq_K ▸ hLag).trans (one_mul _).symm)
    have hL_bot : L = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
      have hmem : (⟨x, hLK.le hx⟩ : K) ∈ L.subgroupOf K := hx
      rw [hLsub_bot, Subgroup.mem_bot] at hmem
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val hmem)
    exact ⟨hL_bot, Subgroup.eq_of_le_of_card_ge hKcent hK_eq_C.ge,
      ⟨Subgroup.isChiefFactor_bot_iff_isMinimalNormal.mp (hL_bot ▸ hLK),
        isPretransitive_of_isSemiregular_of_natCard_eq (hM.isSemiregular_centralizer.of_le hKcent)
          hM.finite_carrier hK_eq_Ω⟩,
      fun hEq ↦ hMK hEq.symm.le⟩

/-- **Chief-factor plinth containment**: if $M$ is a plinth of $(G, \Omega)$ and $K / L$ is a chief
factor of $G$ with $|M| \le |K / L|$, then $K$ contains a plinth $P$ of $(G, \Omega)$. -/
theorem exists_isPlinth_le_of_isChiefFactor_of_card_le {M L K : Subgroup G} (hM : IsPlinth Ω M)
    (hLK : Subgroup.IsChiefFactor L K)
    (hcard : let _ : L.Normal := hLK.normal_left
      Nat.card M ≤ Nat.card (↥K ⧸ L.subgroupOf K)) :
    ∃ P : Subgroup G, IsPlinth Ω P ∧ P ≤ K :=
  (le_or_eq_centralizer_of_isChiefFactor_of_card_le hM hLK hcard).elim
    (fun hMK ↦ ⟨M, hM, hMK⟩) (fun h ↦ ⟨K, h.2.2.1, le_rfl⟩)

/-- Chief-factor plinth containment when $K / L \simeq^* M$. -/
theorem exists_isPlinth_le_of_isChiefFactor_mulEquiv {M L K : Subgroup G} (hM : IsPlinth Ω M)
    (hLK : Subgroup.IsChiefFactor L K)
    (e : let _ : L.Normal := hLK.normal_left
      Nonempty ((↥K ⧸ L.subgroupOf K) ≃* M)) :
    ∃ P : Subgroup G, IsPlinth Ω P ∧ P ≤ K :=
  let _ : L.Normal := hLK.normal_left; let ⟨e⟩ := e
  exists_isPlinth_le_of_isChiefFactor_of_card_le hM hLK (Nat.card_congr e.toEquiv).symm.le

/-- Chief-factor plinth containment when both a plinth $M$ and the chief factor $K / L$ are
isomorphic to $\mathrm{Fin}\,s \to T$. -/
theorem exists_isPlinth_le_of_isChiefFactor_finPi_mulEquiv {T : Type*} [Group T] {s : ℕ}
    {M L K : Subgroup G} (hM : IsPlinth Ω M) (hLK : Subgroup.IsChiefFactor L K)
    (eM : Nonempty (M ≃* (Fin s → T)))
    (eQ : let _ : L.Normal := hLK.normal_left
      Nonempty ((↥K ⧸ L.subgroupOf K) ≃* (Fin s → T))) :
    ∃ P : Subgroup G, IsPlinth Ω P ∧ P ≤ K :=
  let _ : L.Normal := hLK.normal_left; let ⟨eM⟩ := eM; let ⟨eQ⟩ := eQ
  exists_isPlinth_le_of_isChiefFactor_mulEquiv hM hLK ⟨eQ.trans eM.symm⟩

/-- When $(G, \Omega)$ has a unique plinth $M$, any chief factor $K / L$ with $|M| \le |K / L|$
satisfies $M \le K$. -/
theorem le_of_isChiefFactor_of_unique_isPlinth {M L K : Subgroup G} (hM : IsPlinth Ω M)
    (huniq : ∀ P : Subgroup G, IsPlinth Ω P → P = M) (hLK : Subgroup.IsChiefFactor L K)
    (hcard : let _ : L.Normal := hLK.normal_left
      Nat.card M ≤ Nat.card (↥K ⧸ L.subgroupOf K)) : M ≤ K :=
  let ⟨P, hP, hPK⟩ := exists_isPlinth_le_of_isChiefFactor_of_card_le hM hLK hcard
  huniq P hP ▸ hPK

/-- When $(G, \Omega)$ has a unique plinth $M$, any chief factor $K / L \simeq^* M$ satisfies
$M \le K$. -/
theorem le_of_isChiefFactor_mulEquiv_of_unique_isPlinth {M L K : Subgroup G} (hM : IsPlinth Ω M)
    (huniq : ∀ P : Subgroup G, IsPlinth Ω P → P = M) (hLK : Subgroup.IsChiefFactor L K)
    (e : let _ : L.Normal := hLK.normal_left
      Nonempty ((↥K ⧸ L.subgroupOf K) ≃* M)) : M ≤ K :=
  let _ : L.Normal := hLK.normal_left; let ⟨e⟩ := e
  le_of_isChiefFactor_of_unique_isPlinth hM huniq hLK (Nat.card_congr e.toEquiv).symm.le

end ChiefFactorPlinthContainment

/-! ### 5. Separating concrete witnesses on nontrivial carriers -/

section ConcreteWitnesses

private def signToSwap : ℤˣ →* Equiv.Perm (Fin 2) where
  toFun u := if u = 1 then 1 else Equiv.swap 0 1
  map_one' := rfl
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;> decide

private def signToZModTwo : ℤˣ →* Multiplicative (ZMod 2) where
  toFun u := if u = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
  map_one' := rfl
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;>
      rcases Int.units_eq_one_or b with rfl | rfl <;> decide

/-- Diagonal embedding $\mathrm{Sym}(3) \hookrightarrow A_5 \times
\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ acting on $\{2, 3, 4\} \subset \mathrm{Fin}\,5$,
swapping $\{0, 1\}$ on odd permutations, and recording the sign in the second factor. -/
def innatelyTransitiveDegTwentyHom :
    Equiv.Perm (Fin 3) →* alternatingGroup (Fin 5) × Multiplicative (ZMod 2) where
  toFun τ :=
    (⟨Equiv.permCongr (finSumFinEquiv (m := 2) (n := 3))
        (Equiv.Perm.sumCongr (if Equiv.Perm.sign τ = 1 then 1 else Equiv.swap (0 : Fin 2) 1) τ), by
      rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
      · simp [h]
      · have hsw : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 := by decide
        simp [h, hsw]⟩,
      if Equiv.Perm.sign τ = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2))
  map_one' := by
    refine Prod.ext (Subtype.ext ?_) (by simp)
    change Equiv.permCongr (finSumFinEquiv (m := 2) (n := 3))
      (Equiv.Perm.sumCongr (if Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) = 1 then 1
        else Equiv.swap (0 : Fin 2) 1) 1) = 1
    simp only [Equiv.Perm.sign_one, ↓reduceIte, Equiv.Perm.sumCongr_one]; ext i; simp
  map_mul' τ₁ τ₂ := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · change Equiv.permCongr (finSumFinEquiv (m := 2) (n := 3))
        (Equiv.Perm.sumCongrHom (Fin 2) (Fin 3)
          (signToSwap (Equiv.Perm.sign (τ₁ * τ₂)), τ₁ * τ₂)) =
        Equiv.permCongr (finSumFinEquiv (m := 2) (n := 3))
          (Equiv.Perm.sumCongrHom (Fin 2) (Fin 3) (signToSwap (Equiv.Perm.sign τ₁), τ₁)) *
        Equiv.permCongr (finSumFinEquiv (m := 2) (n := 3))
          (Equiv.Perm.sumCongrHom (Fin 2) (Fin 3) (signToSwap (Equiv.Perm.sign τ₂), τ₂))
      rw [← Equiv.permCongr_mul, ← map_mul]
      change finSumFinEquiv.permCongr ((Equiv.Perm.sumCongrHom (Fin 2) (Fin 3))
          (signToSwap (Equiv.Perm.sign (τ₁ * τ₂)), τ₁ * τ₂)) =
        finSumFinEquiv.permCongr ((Equiv.Perm.sumCongrHom (Fin 2) (Fin 3))
          (signToSwap (Equiv.Perm.sign τ₁) * signToSwap (Equiv.Perm.sign τ₂), τ₁ * τ₂))
      rw [← map_mul, ← map_mul]
    · change signToZModTwo (Equiv.Perm.sign (τ₁ * τ₂)) =
        signToZModTwo (Equiv.Perm.sign τ₁) * signToZModTwo (Equiv.Perm.sign τ₂)
      simp [map_mul]

/-- The order-$6$ diagonal subgroup
$U \le A_5 \times \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ obtained as the range of
`innatelyTransitiveDegTwentyHom`. -/
def innatelyTransitiveDegTwentySubgroup :
    Subgroup (alternatingGroup (Fin 5) × Multiplicative (ZMod 2)) :=
  innatelyTransitiveDegTwentyHom.range

/-- Definitional equality unfolding `innatelyTransitiveDegTwentySubgroup`. -/
theorem innatelyTransitiveDegTwentySubgroup_def :
    innatelyTransitiveDegTwentySubgroup = innatelyTransitiveDegTwentyHom.range := rfl

private lemma innatelyTransitiveDegTwentyHom_fst_injective :
    Function.Injective (fun τ ↦ (innatelyTransitiveDegTwentyHom τ).1) := fun τ₁ τ₂ hEq ↦ by
  have hperm : (innatelyTransitiveDegTwentyHom τ₁).1.1 =
      (innatelyTransitiveDegTwentyHom τ₂).1.1 := congrArg Subtype.val hEq
  ext j; let e := finSumFinEquiv (m := 2) (n := 3)
  have hj := congrArg (fun p : Equiv.Perm (Fin 5) ↦ e.symm (p (e (Sum.inr j)))) hperm
  change e.symm (Equiv.permCongr e (Equiv.Perm.sumCongr _ τ₁) (e (Sum.inr j))) =
    e.symm (Equiv.permCongr e (Equiv.Perm.sumCongr _ τ₂) (e (Sum.inr j))) at hj
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.Perm.sumCongr_apply,
    Sum.map_inr] at hj
  exact congrArg Fin.val (Sum.inr.inj hj)

/-- **Degree-$20$ separating witness** (strict separation between innately transitive and
quasiprimitive actions): $G = A_5 \times \mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$ acting
on $G / U$ ($|G / U| = 20$, $|U| = 6$) is faithful and innately transitive with unique plinth
$A_5 \times \bot$, yet neither quasiprimitive nor primitive. -/
theorem innatelyTransitive_not_isQuasiPreprimitive_witness_deg_twenty :
    let G := alternatingGroup (Fin 5) × Multiplicative (ZMod 2)
    let U := innatelyTransitiveDegTwentySubgroup
    let M : Subgroup G := (MonoidHom.snd (alternatingGroup (Fin 5)) (Multiplicative (ZMod 2))).ker
    Nontrivial (G ⧸ U) ∧ Nat.card (G ⧸ U) = 20 ∧ FaithfulSMul G (G ⧸ U) ∧
      IsInnatelyTransitive G (G ⧸ U) ∧ IsPlinth (G ⧸ U) M ∧
      (∀ P : Subgroup G, IsPlinth (G ⧸ U) P → P = M) ∧
      ¬ IsQuasiPreprimitive G (G ⧸ U) ∧ ¬ IsPreprimitive G (G ⧸ U) := by
  let A₅ := alternatingGroup (Fin 5); let C₂ := Multiplicative (ZMod 2)
  let G := A₅ × C₂; let U := innatelyTransitiveDegTwentySubgroup
  let M : Subgroup G := (MonoidHom.snd A₅ C₂).ker
  let q₀ : G ⧸ U := QuotientGroup.mk (1 : G)
  have hcardA₅ : Nat.card A₅ = 60 := by
    have h := Subgroup.card_mul_index (alternatingGroup (Fin 5))
    rw [alternatingGroup.index_eq_two, Nat.card_perm, Nat.card_fin] at h
    have h120 : Nat.factorial 5 = 120 := by decide
    change Nat.card A₅ * 2 = Nat.factorial 5 at h; omega
  have hcardG : Nat.card G = 120 := by
    rw [Nat.card_prod, hcardA₅, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hinj : Function.Injective innatelyTransitiveDegTwentyHom := fun _ _ hEq ↦
    innatelyTransitiveDegTwentyHom_fst_injective (congrArg Prod.fst hEq)
  have hcardU : Nat.card U = 6 := by
    change Nat.card (Set.range innatelyTransitiveDegTwentyHom) = 6
    rw [← Nat.card_congr (Equiv.ofInjective innatelyTransitiveDegTwentyHom hinj),
      Nat.card_perm, Nat.card_fin]
    decide
  have hcardQ : Nat.card (G ⧸ U) = 20 := by
    have h := Subgroup.card_mul_index U; rw [Subgroup.index_eq_card] at h
    change Nat.card U * Nat.card (G ⧸ U) = Nat.card G at h; rw [hcardU, hcardG] at h; omega
  have hnt : Nontrivial (G ⧸ U) := Finite.one_lt_card_iff_nontrivial.mp (by rw [hcardQ]; decide)
  have hfaith : FaithfulSMul G (G ⧸ U) := by
    refine ⟨fun {g₁ g₂} hEq ↦ ?_⟩
    let K : Subgroup G := (MulAction.toPermHom G (G ⧸ U)).ker
    have hKleU : K ≤ U := fun g hg ↦ by
      have h1 : g • q₀ = q₀ := by simpa [K] using Equiv.Perm.ext_iff.mp hg q₀
      have hmk : (QuotientGroup.mk g : G ⧸ U) = QuotientGroup.mk 1 := by simpa [q₀] using h1
      simpa using (QuotientGroup.eq.mp hmk.symm)
    have hKmapNorm : (K.map (MonoidHom.fst A₅ C₂)).Normal :=
      Subgroup.Normal.map inferInstance _ fun a ↦ ⟨(a, 1), rfl⟩
    have hKmapBot : K.map (MonoidHom.fst A₅ C₂) = ⊥ :=
      hKmapNorm.eq_bot_or_eq_top.resolve_right fun htop ↦ by
        let γ : A₅ := ⟨Equiv.swap (0 : Fin 5) 2 * Equiv.swap 1 3,
          Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
        obtain ⟨⟨a, c⟩, hacK, haEq⟩ := Subgroup.mem_map.mp (htop.symm ▸ Subgroup.mem_top γ)
        obtain ⟨τ, hτ⟩ := hKleU hacK
        have hγ0 : (γ : Equiv.Perm (Fin 5)) 0 = (innatelyTransitiveDegTwentyHom τ).1.1 0 :=
          congrArg (fun p : A₅ ↦ p.1 0) (haEq.symm.trans (congrArg Prod.fst hτ.symm))
        have hlt : ((innatelyTransitiveDegTwentyHom τ).1.1 0).1 < 2 := by
          let e := finSumFinEquiv (m := 2) (n := 3)
          have h0 : (innatelyTransitiveDegTwentyHom τ).1.1 0 =
              e (Sum.inl ((if Equiv.Perm.sign τ = 1 then 1 else Equiv.swap (0 : Fin 2) 1) 0)) := by
            change (Equiv.permCongr e (Equiv.Perm.sumCongr _ τ)) (e (Sum.inl 0)) = _
            simp [Equiv.permCongr_apply]
          rw [h0]
          by_cases hs : Equiv.Perm.sign τ = 1
          · simp only [hs, ↓reduceIte, Equiv.Perm.coe_one, id_eq]; decide
          · simp only [hs, ↓reduceIte]; decide
        have hval : ((γ : Equiv.Perm (Fin 5)) 0).1 = 2 := by decide
        omega
    have hKbot : K = ⊥ := eq_bot_iff.mpr fun ⟨a, c⟩ hacK ↦ by
      have ha1 : a = 1 := Subgroup.mem_bot.mp
        (hKmapBot ▸ Subgroup.mem_map_of_mem (MonoidHom.fst A₅ C₂) hacK)
      obtain ⟨τ, hτ⟩ := hKleU hacK
      have hτ1 : τ = 1 := innatelyTransitiveDegTwentyHom_fst_injective
        (((congrArg Prod.fst hτ).trans ha1).trans (by simp [map_one]))
      have hc1 : c = 1 := (congrArg Prod.snd hτ).symm.trans (by simp [hτ1, map_one])
      exact Subgroup.mem_bot.mpr (Prod.ext ha1 hc1)
    have hmem : g₂⁻¹ * g₁ ∈ K := by
      change MulAction.toPermHom G (G ⧸ U) (g₂⁻¹ * g₁) = 1
      ext q; change (g₂⁻¹ * g₁) • q = q; rw [mul_smul, inv_smul_eq_iff, hEq q]
    rw [hKbot, Subgroup.mem_bot] at hmem; exact (inv_mul_eq_one.mp hmem).symm
  have hMmin : PaperLib.Subgroup.IsMinimalNormal M := by
    refine ⟨inferInstance, fun hbot ↦ ?_, fun K hK hKM ↦ ?_⟩
    · obtain ⟨a, ha⟩ := exists_ne (1 : A₅)
      have hmem : (a, (1 : C₂)) ∈ M := rfl
      rw [hbot, Subgroup.mem_bot] at hmem; exact ha (congrArg Prod.fst hmem)
    · have hnorm : (K.map (MonoidHom.fst A₅ C₂)).Normal :=
        Subgroup.Normal.map hK _ fun x ↦ ⟨(x, 1), rfl⟩
      rcases hnorm.eq_bot_or_eq_top with hbot | htop
      · left; refine eq_bot_iff.mpr fun p hp ↦ Subgroup.mem_bot.mpr <| Prod.ext ?_ (hKM hp)
        exact Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_map_of_mem (MonoidHom.fst A₅ C₂) hp)
      · right; refine le_antisymm hKM fun p hp ↦ ?_
        obtain ⟨q, hqK, hq1⟩ := Subgroup.mem_map.mp (htop.symm ▸ Subgroup.mem_top p.1)
        exact (Prod.ext hq1 ((hKM hqK).trans hp.symm) : q = p) ▸ hqK
  have hMtrans : IsPretransitive M (G ⧸ U) := by
    let sw : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let τ₀ : A₅ := (innatelyTransitiveDegTwentyHom sw).1
    have hsw_snd : (innatelyTransitiveDegTwentyHom sw).2 = Multiplicative.ofAdd (1 : ZMod 2) := by
      have hsw : Equiv.Perm.sign sw = -1 := by decide
      change (if Equiv.Perm.sign sw = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)) =
        Multiplicative.ofAdd (1 : ZMod 2)
      simp [hsw]
    have hτ₀U : (τ₀, Multiplicative.ofAdd (1 : ZMod 2)) ∈ U := ⟨sw, Prod.ext rfl hsw_snd⟩
    have hfrom : ∀ q : G ⧸ U, ∃ m : M, m • q₀ = q := fun q ↦ by
      refine QuotientGroup.induction_on q fun ⟨a, c⟩ ↦ ?_
      have hc : c = 1 ∨ c = Multiplicative.ofAdd (1 : ZMod 2) := by
        have hlt2 : (Multiplicative.toAdd c).val < 2 := ZMod.val_lt _
        have hadd : Multiplicative.toAdd c = (0 : ZMod 2) ∨
            Multiplicative.toAdd c = (1 : ZMod 2) := by
          rcases (by omega : (Multiplicative.toAdd c).val = 0 ∨
              (Multiplicative.toAdd c).val = 1) with hv | hv
          · left; exact ZMod.val_injective 2 hv
          · right; exact ZMod.val_injective 2 hv
        exact hadd.imp (fun h0 ↦ Multiplicative.toAdd.injective (by simpa using h0))
          (fun h1 ↦ Multiplicative.toAdd.injective (by simpa using h1))
      rcases hc with rfl | rfl
      · exact ⟨⟨(a, 1), rfl⟩, by change QuotientGroup.mk ((a, 1) * (1 : G)) = _; simp⟩
      · refine ⟨⟨(a * τ₀⁻¹, 1), rfl⟩, ?_⟩
        change QuotientGroup.mk ((a * τ₀⁻¹, (1 : C₂)) * (1 : G)) =
          QuotientGroup.mk (a, Multiplicative.ofAdd (1 : ZMod 2))
        rw [mul_one, QuotientGroup.eq]
        have hmul : (a * τ₀⁻¹, (1 : C₂))⁻¹ * (a, Multiplicative.ofAdd (1 : ZMod 2)) =
            (τ₀, Multiplicative.ofAdd (1 : ZMod 2)) := by ext <;> simp [mul_assoc]
        exact hmul ▸ hτ₀U
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨m₁, hm₁⟩ := hfrom x; obtain ⟨m₂, hm₂⟩ := hfrom y
    exact ⟨m₂ * m₁⁻¹, by rw [mul_smul, ← hm₁, inv_smul_smul, hm₂]⟩
  have hMplinth : IsPlinth (G ⧸ U) M := ⟨hMmin, hMtrans⟩
  have huniq : ∀ P : Subgroup G, IsPlinth (G ⧸ U) P → P = M := fun P hP ↦ by
    by_contra hne
    have hcardEq := (natCard_eq_of_isPlinth_of_ne hMplinth hP (Ne.symm hne)).1
    let eM : A₅ ≃* M :=
      { toFun := fun a ↦ ⟨(a, 1), rfl⟩, invFun := fun m ↦ m.1.1, left_inv := fun _ ↦ rfl,
        right_inv := fun ⟨⟨_, _⟩, hb⟩ ↦ Subtype.ext (Prod.ext rfl hb.symm),
        map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (mul_one 1).symm) }
    have hM60 : Nat.card M = 60 := by rw [← Nat.card_congr eM.toEquiv, hcardA₅]
    omega
  have hnotQ : ¬ IsQuasiPreprimitive G (G ⧸ U) := fun hQ ↦ by
    let N : Subgroup G := (MonoidHom.fst A₅ C₂).ker
    have hNne : N ≠ ⊥ := fun hbot ↦ by
      have hmem : ((1 : A₅), Multiplicative.ofAdd (1 : ZMod 2)) ∈ N := rfl
      rw [hbot, Subgroup.mem_bot] at hmem
      have h1 : Multiplicative.ofAdd (1 : ZMod 2) = 1 := congrArg Prod.snd hmem
      revert h1; decide
    have hNtrans : IsPretransitive N (G ⧸ U) :=
      ((isQuasiPreprimitive_iff_nontrivial_and_forall_normal_ne_bot G (G ⧸ U)).mp hQ).2
        N inferInstance hNne
    let eN : C₂ ≃* N :=
      { toFun := fun c ↦ ⟨(1, c), rfl⟩, invFun := fun n ↦ n.1.2, left_inv := fun _ ↦ rfl,
        right_inv := fun ⟨⟨_, _⟩, ha⟩ ↦ Subtype.ext (Prod.ext ha.symm rfl),
        map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext (mul_one 1).symm rfl) }
    have hNcard : Nat.card N = 2 := by
      rw [← Nat.card_congr eN.toEquiv, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hle : Nat.card (G ⧸ U) ≤ Nat.card N :=
      Nat.card_le_card_of_surjective (fun n : N ↦ n • q₀) (hNtrans.exists_smul_eq q₀)
    omega
  exact ⟨hnt, hcardQ, hfaith, ⟨⟨M, hMplinth⟩⟩, hMplinth, huniq, hnotQ,
    fun _ ↦ hnotQ (IsPreprimitive.isQuasiPreprimitive (M := G) (α := G ⧸ U))⟩

/-- Positive witness (unique abelian plinth): $\mathrm{Sym}(3)$ on $\mathrm{Fin}(3)$ is innately
transitive with unique abelian plinth $A_3$, holomorph affine, and primitive. -/
theorem innatelyTransitive_unique_abelian_plinth_witness_perm_fin_three :
    IsInnatelyTransitive (Equiv.Perm (Fin 3)) (Fin 3) ∧
      IsPlinth (Fin 3) (alternatingGroup (Fin 3)) ∧
      (∀ P : Subgroup (Equiv.Perm (Fin 3)), IsPlinth (Fin 3) P → P = alternatingGroup (Fin 3)) ∧
      IsHolomorphAffine (Equiv.Perm (Fin 3)) (Fin 3) ∧
      IsPreprimitive (Equiv.Perm (Fin 3)) (Fin 3) := by
  have hw := affine_socle_witness_perm_fin_three
  have hReg : IsRegular (alternatingGroup (Fin 3)) (Fin 3) := hw.2.2.2.1 ▸ hw.2.2.2.2.1
  have hP : IsPlinth (Fin 3) (alternatingGroup (Fin 3)) :=
    ⟨PaperLib.Subgroup.isMinimalNormal_alternatingGroup_fin_three, hReg.isPretransitive⟩
  have : IsMulCommutative (alternatingGroup (Fin 3)) :=
    alternatingGroup.isMulCommutative_of_card_le_three (by simp)
  have hstr := abelian_plinth_structure hP
  exact ⟨⟨⟨alternatingGroup (Fin 3), hP⟩⟩, hP,
    fun P hP' ↦ hstr.2.2.1 P hP'.1, hstr.2.2.2.2.2.1, hstr.2.2.2.2.2.2.1⟩

open scoped TwoSided in
/-- Positive witness (two plinths): the two-sided action of $A_5 \times A_5$ on $A_5$ is innately
transitive with two distinct regular nonabelian plinths $A_5 \times \bot$ and $\bot \times A_5$,
hence primitive. -/
theorem innatelyTransitive_two_plinths_witness_alternatingGroup_fin_five :
    let T := alternatingGroup (Fin 5)
    let M : Subgroup (T × T) := (MonoidHom.snd T T).ker
    let N : Subgroup (T × T) := (MonoidHom.fst T T).ker
    IsInnatelyTransitive (T × T) T ∧ IsPlinth T M ∧ IsPlinth T N ∧ M ≠ N ∧
      Subgroup.centralizer (M : Set (T × T)) = N ∧ Subgroup.socle (T × T) = M ⊔ N ∧
      IsPreprimitive (T × T) T := by
  let T := alternatingGroup (Fin 5)
  let M : Subgroup (T × T) := (MonoidHom.snd T T).ker
  let N : Subgroup (T × T) := (MonoidHom.fst T T).ker
  have hw := twoSidedMulAction_witness_alternatingGroup_fin_five
  have : FaithfulSMul (T × T) T := hw.1
  have hM : IsPlinth T M := ⟨hw.2.2.1, hw.2.2.2.2.2.1.isPretransitive⟩
  have hN : IsPlinth T N := ⟨hw.2.2.2.1, hw.2.2.2.2.2.2.1.isPretransitive⟩
  have hMN : M ≠ N := hw.2.2.2.2.1
  exact ⟨⟨⟨M, hM⟩⟩, hM, hN, hMN, centralizer_eq_of_isPlinth_of_ne hM hN hMN,
    socle_eq_sup_of_isPlinth_of_ne hM hN hMN, isPreprimitive_of_isPlinth_of_ne hM hN hMN⟩

/-- Negative witness for `IsInnatelyTransitive`: the regular left-translation action of
$\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ on itself is nontrivial, faithful, and regular
(hence transitive), yet not innately transitive. -/
theorem not_isInnatelyTransitive_multiplicative_zmod_four :
    Nontrivial (Multiplicative (ZMod 4)) ∧
      FaithfulSMul (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4)) ∧
      IsPretransitive (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4)) ∧
      IsRegular (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4)) ∧
      ¬ IsInnatelyTransitive (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4)) := by
  have hreg := isRegular_self (Multiplicative (ZMod 4))
  refine ⟨⟨⟨1, Multiplicative.ofAdd (1 : ZMod 4), by decide⟩⟩, inferInstance,
    hreg.isPretransitive, hreg, fun hIT ↦ ?_⟩
  obtain ⟨M, hM⟩ := hIT.exists_isPlinth
  have hMreg : IsRegular M (Multiplicative (ZMod 4)) := hM.isRegular_of_isMulCommutative
  have hMtop : M = ⊤ := Subgroup.eq_top_of_card_eq M hMreg.natCard_eq
  exact PaperLib.Subgroup.not_isMinimalNormal_top_multiplicative_zmod_four (hMtop ▸ hM.1)

end ConcreteWitnesses

end MulAction

namespace Subgroup

/-- Positive witness for `Subgroup.IsChiefFactor`: $(\bot, A_3)$ is a chief factor of
$\mathrm{Sym}(3)$. -/
theorem isChiefFactor_bot_alternatingGroup_fin_three :
    IsChiefFactor (⊥ : Subgroup (Equiv.Perm (Fin 3))) (alternatingGroup (Fin 3)) :=
  isChiefFactor_bot_iff_isMinimalNormal.mpr
    PaperLib.Subgroup.isMinimalNormal_alternatingGroup_fin_three

/-- Negative witness for `Subgroup.IsChiefFactor`: $(\bot, \top)$ is not a chief factor of
$\mathrm{Sym}(3)$, as $A_3$ lies strictly between $\bot$ and $\top$. -/
theorem not_isChiefFactor_bot_top_perm_fin_three :
    ¬ IsChiefFactor (⊥ : Subgroup (Equiv.Perm (Fin 3))) ⊤ := by
  rw [isChiefFactor_bot_iff_isMinimalNormal]; intro htop
  have hA := PaperLib.Subgroup.isMinimalNormal_alternatingGroup_fin_three
  rcases htop.eq_bot_or_eq_self hA.normal le_top with hbot | hEq
  · exact hA.ne_bot hbot
  · have hmem : Equiv.swap (0 : Fin 3) 1 ∈ alternatingGroup (Fin 3) := hEq ▸ Subgroup.mem_top _
    rw [Equiv.Perm.mem_alternatingGroup] at hmem; revert hmem; decide

end Subgroup
