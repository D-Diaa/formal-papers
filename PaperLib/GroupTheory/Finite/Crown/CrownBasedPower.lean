module

public import PaperLib.GroupTheory.Finite.GeneratingGraph
public import PaperLib.GroupTheory.FiniteSimpleGroup.Classification.SemisimpleSocle
public import PaperLib.GroupTheory.QuotientGroup.Subdirect
public import TauCeti.GroupTheory.Perm.WreathProduct.Basic

/-!
# Finite Monolithic Groups, Crown-Based Powers, and Wreath Transitivity

This module develops finite monolithic groups with non-abelian socle, crown-based powers $L_k$,
coordinate projections, restrictions, and single-coordinate socle embeddings, the
quotient-centralizing automorphism subgroup $X = C_{\mathrm{Aut}(L)}(L / \mathrm{Soc}(L))$ acting
freely on generating socle-perturbation tuples, the Dalla Volta–Lucchini orbit criterion for
$t$-generation of $L_\eta$, and the wreath product $K = X \wr \mathrm{Sym}(\delta)$ acting
transitively on generating tuples at maximum rank $\delta(L, t)$.

## Main declarations

- `Group.IsMonolithicNonabelianSocle` (`Group.isMonolithicNonabelianSocle_def`,
  `Group.isMonolithicNonabelianSocle_iff`, `MulEquiv.isMonolithicNonabelianSocle_iff`),
  `Group.IsMonolithicNonabelianSocle.monolith_eq_socle`,
  `Group.IsMonolithicNonabelianSocle.isMinimalNormal_socle`,
  `Group.IsMonolithicNonabelianSocle.le_of_normal_of_ne_bot`,
  `Group.IsMonolithicNonabelianSocle.isPerfect_socle`,
  `Group.IsMonolithicNonabelianSocle.center_socle_eq_bot`,
  `Group.IsMonolithicNonabelianSocle.centralizer_socle_eq_bot`,
  `Group.IsMonolithicNonabelianSocle.center_eq_bot`,
  `Group.IsMonolithicNonabelianSocle.solvableRadical_eq_bot`,
  `Group.IsMonolithicNonabelianSocle.not_isCyclic`,
  `Group.IsMonolithicNonabelianSocle.two_le_rank`,
  `MulAut.conj_injective_of_isMonolithicNonabelianSocle`,
  `MulAut.socle_eq_map_conj_of_isMonolithicNonabelianSocle`,
  `MulAut.instIsMonolithicNonabelianSocle`.
- `Group.crownBasedPower`, `Group.crownBasedPowerProj`, `Group.crownBasedPowerSocle`,
  `Group.crownBasedPowerSocleMulEquiv`, `Group.crownBasedPowerMk`,
  `Group.crownBasedPowerRestrict`, `Group.crownSocleSingle`,
  `Group.autCentralizingQuotientSocle`, `Group.crownGenTuples`, `Group.crownBasedPowerMaxRank`,
  `Group.isMinimalNormal_range_crownSocleSingle`,
  `Group.mem_of_forall_range_crownSocleSingle_le`, `Group.crownBasedPowerSocle_eq_socle`.
- `Group.closure_crownBasedPowerMk_eq_top_iff`, `Group.crownBasedPowerMaxRank_eq_card_orbits`,
  `Group.isDGenerated_crownBasedPower_iff_le_maxRank`,
  `Group.le_crownBasedPowerMaxRank_of_surjective`,
  `Group.closure_crownBasedPowerMk_maxRank_eq_top_iff`,
  `Group.crownWreath`, `Group.crownWreathProj`, `Group.crownWreathSingle`,
  `Group.crownSocleToWreath`, `Group.exists_crownWreath_smul_eq_of_closure_eq_top`.
- Concrete witnesses on `alternatingGroup (Fin 5)`, `Equiv.Perm (Fin 5)`, and
  `Multiplicative (ZMod 4)`: `instIsMonolithicNonabelianSocleAlternatingGroupFinFive`,
  `instIsMonolithicNonabelianSoclePermFinFive`,
  `Group.nontrivial_crownBasedPower_perm_fin_five`,
  `Group.not_isMonolithicNonabelianSocle_multiplicative_zmod_four`.
-/

@[expose] public section

open scoped IsMulCommutative commutatorElement Pointwise

/-! ### 1. Finite Monolithic Groups with Non-Abelian Socle -/

namespace Group

/-- A group `L` is **monolithic with non-abelian socle** if `Group.IsMonolithic L` holds and
`Subgroup.socle L` is not multiplicatively commutative. -/
class IsMonolithicNonabelianSocle (L : Type*) [Group L] : Prop extends IsMonolithic L where
  /-- The socle of `L` is not multiplicatively commutative. -/
  not_isMulCommutative_socle : ¬ IsMulCommutative (Subgroup.socle L)

/-- Definitional equality unfolding `Group.IsMonolithicNonabelianSocle`. -/
theorem isMonolithicNonabelianSocle_def (L : Type*) [Group L] :
    IsMonolithicNonabelianSocle L = (IsMonolithic L ∧ ¬ IsMulCommutative (Subgroup.socle L)) :=
  propext ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h₁, h₂⟩ ↦ @IsMonolithicNonabelianSocle.mk _ _ h₁ h₂⟩

@[simp, grind =] theorem isMonolithicNonabelianSocle_iff {L : Type*} [Group L] :
    IsMonolithicNonabelianSocle L ↔ IsMonolithic L ∧ ¬ IsMulCommutative (Subgroup.socle L) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h₁, h₂⟩ ↦ @IsMonolithicNonabelianSocle.mk _ _ h₁ h₂⟩

end Group

/-- Group isomorphisms preserve `Group.IsMonolithicNonabelianSocle`. -/
theorem MulEquiv.isMonolithicNonabelianSocle_iff {L₁ L₂ : Type*} [Group L₁] [Group L₂]
    (e : L₁ ≃* L₂) :
    Group.IsMonolithicNonabelianSocle L₁ ↔ Group.IsMonolithicNonabelianSocle L₂ := by
  rw [Group.isMonolithicNonabelianSocle_iff, Group.isMonolithicNonabelianSocle_iff,
    Group.isMonolithic_congr e]
  let eSoc : Subgroup.socle L₁ ≃* Subgroup.socle L₂ :=
    (e.subgroupMap (Subgroup.socle L₁)).trans (MulEquiv.subgroupCongr e.map_socle)
  exact and_congr_right fun _ ↦ not_congr
    ⟨fun _ ↦ eSoc.surjective.isMulCommutative, fun _ ↦ eSoc.symm.surjective.isMulCommutative⟩

namespace Group.IsMonolithicNonabelianSocle
section FiniteMonolithic
variable {L : Type*} [Group L] [Finite L] [hL : IsMonolithicNonabelianSocle L]

private lemma isMinimalNormal_monolith_of_isMonolithic {M : Type*} [Group M] [Finite M]
    [hM : IsMonolithic M] : PaperLib.Subgroup.IsMinimalNormal (monolith M) := by
  obtain ⟨A, hA, hAm⟩ := Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot hM.monolith_ne_bot
  have := hA.normal; exact (le_antisymm hAm (monolith_le_of_normal_ne_bot hA.ne_bot)) ▸ hA

/-- In a finite monolithic group `L`, `Group.monolith L` equals `Subgroup.socle L`. -/
theorem monolith_eq_socle : monolith L = Subgroup.socle L := by
  refine le_antisymm (Subgroup.le_socle_of_isMinimalNormal isMinimalNormal_monolith_of_isMonolithic)
    (Subgroup.socle_le_iff.mpr fun A hA ↦ ?_)
  have := hA.normal
  exact ((hA.eq_bot_or_eq_self inferInstance
    (monolith_le_of_normal_ne_bot hA.ne_bot)).resolve_left hL.monolith_ne_bot).symm.le

/-- In a finite monolithic group with non-abelian socle, `Subgroup.socle L` is minimal normal. -/
theorem isMinimalNormal_socle : PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle L) :=
  monolith_eq_socle (L := L) ▸ isMinimalNormal_monolith_of_isMonolithic

/-- Every nontrivial normal subgroup `K ⊴ L` contains `Subgroup.socle L`. -/
theorem le_of_normal_of_ne_bot {K : Subgroup L} [K.Normal] (hne : K ≠ ⊥) : Subgroup.socle L ≤ K :=
  monolith_eq_socle (L := L) ▸ monolith_le_of_normal_ne_bot hne

/-- The socle of a finite monolithic group with non-abelian socle is perfect. -/
theorem isPerfect_socle : IsPerfect (Subgroup.socle L) :=
  ((isMinimalNormal_socle (L := L)).isMulCommutative_or_isPerfect_and_center_eq_bot.resolve_left
    hL.not_isMulCommutative_socle).1

/-- The socle of a finite monolithic group with non-abelian socle is centerless. -/
theorem center_socle_eq_bot : Subgroup.center (Subgroup.socle L) = ⊥ :=
  ((isMinimalNormal_socle (L := L)).isMulCommutative_or_isPerfect_and_center_eq_bot.resolve_left
    hL.not_isMulCommutative_socle).2

/-- In a finite monolithic group `L` with non-abelian socle, `C_L(Soc(L)) = ⊥`. -/
@[simp] theorem centralizer_socle_eq_bot : Subgroup.centralizer (Subgroup.socle L : Set L) = ⊥ := by
  by_contra hne; have hle := le_of_normal_of_ne_bot (L := L) hne
  exact hL.not_isMulCommutative_socle <| .of_comm fun a b ↦ Subtype.ext <|
    (Subgroup.mem_centralizer_iff.mp (hle b.2)) a.1 a.2

/-- Every finite monolithic group `L` with non-abelian socle is centerless (`Z(L) = ⊥`). -/
@[simp] theorem center_eq_bot : Subgroup.center L = ⊥ := by
  rw [← le_bot_iff, ← centralizer_socle_eq_bot (L := L)]
  exact fun z hz ↦ Subgroup.mem_centralizer_iff.mpr fun n _ ↦ Subgroup.mem_center_iff.mp hz n

/-- Every finite monolithic group `L` with non-abelian socle has trivial solvable radical. -/
@[simp] theorem solvableRadical_eq_bot : Subgroup.solvableRadical L = ⊥ := by
  by_contra hne
  have hle : Subgroup.socle L ≤ Subgroup.solvableRadical L := le_of_normal_of_ne_bot hne
  have : Nontrivial (Subgroup.socle L) :=
    (Subgroup.nontrivial_iff_ne_bot _).mpr (isMinimalNormal_socle (L := L)).ne_bot
  have := isPerfect_socle (L := L)
  exact IsPerfect.not_isSolvable (Subgroup.socle L)
    (isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hle))

end FiniteMonolithic

/-- No monolithic group `L` with non-abelian socle is cyclic. -/
theorem not_isCyclic {L : Type*} [Group L] [hL : IsMonolithicNonabelianSocle L] : ¬ IsCyclic L :=
  fun _ ↦ hL.not_isMulCommutative_socle inferInstance

/-- Every finitely generated monolithic group `L` with non-abelian socle has `2 ≤ Group.rank L`. -/
theorem two_le_rank {L : Type*} [Group L] [Group.FG L] [IsMonolithicNonabelianSocle L] :
    2 ≤ Group.rank L := by
  by_contra! hlt; have hpos : 0 < Group.rank L := Group.rank_pos L
  have h1 : Group.rank L = 1 := by omega
  obtain ⟨s, hs⟩ := isDGenerated_iff_exists_fin_range.mp ((isDGenerated_rank L).mono h1.le)
  have hrange : Set.range s = {s 0} := by ext x; simp [eq_comm]
  exact not_isCyclic (L := L) (isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨s 0, by rw [Subgroup.zpowers_eq_closure]; simpa [hrange] using hs⟩)

end Group.IsMonolithicNonabelianSocle

section MulAutMonolithic
variable {L : Type*} [Group L] [Finite L] [Group.IsMonolithicNonabelianSocle L]

/-- Inner conjugation `MulAut.conj : L →* MulAut L` is injective when `L` is finite monolithic
with non-abelian socle. -/
theorem MulAut.conj_injective_of_isMonolithicNonabelianSocle :
    Function.Injective (MulAut.conj (G := L)) := by
  rw [← MonoidHom.ker_eq_bot_iff, MulAut.ker_conj_eq_center,
    Group.IsMonolithicNonabelianSocle.center_eq_bot]

private lemma centralizer_map_conj_socle_eq_bot :
    Subgroup.centralizer (((Subgroup.socle L).map (MulAut.conj (G := L)) :
      Subgroup (MulAut L)) : Set (MulAut L)) = ⊥ := by
  refine eq_bot_iff.mpr fun α hα ↦ Subgroup.mem_bot.mpr <| MulEquiv.ext fun l ↦ ?_
  have hfix : ∀ n ∈ Subgroup.socle L, α n = n := fun n hn ↦ by
    have hcomm := Subgroup.mem_centralizer_iff.mp hα (MulAut.conj n) ⟨n, hn, rfl⟩
    exact MulAut.conj_injective_of_isMonolithicNonabelianSocle <| by
      rw [← MulAut.mul_conj_mul_inv α n, ← hcomm, mul_assoc, mul_inv_cancel, mul_one]
  have hc : l⁻¹ * α l ∈ Subgroup.centralizer (Subgroup.socle L : Set L) :=
    Subgroup.mem_centralizer_iff.mpr fun n hn ↦ by
      have hln := (Subgroup.instNormalSocle (G := L)).conj_mem n hn l
      have h1 : α l * n * (α l)⁻¹ = l * n * l⁻¹ := by
        calc α l * n * (α l)⁻¹ = α l * α n * (α l)⁻¹ := by rw [hfix n hn]
          _ = α (l * n * l⁻¹) := by simp [map_mul]
          _ = l * n * l⁻¹ := hfix _ hln
      calc n * (l⁻¹ * α l) = l⁻¹ * (l * n * l⁻¹) * α l := by group
        _ = l⁻¹ * (α l * n * (α l)⁻¹) * α l := by rw [← h1]
        _ = (l⁻¹ * α l) * n := by group
  rw [Group.IsMonolithicNonabelianSocle.centralizer_socle_eq_bot, Subgroup.mem_bot,
    inv_mul_eq_one] at hc
  exact hc.symm

private lemma isMinimalNormal_map_conj_socle :
    PaperLib.Subgroup.IsMinimalNormal ((Subgroup.socle L).map (MulAut.conj (G := L))) := by
  let S : Subgroup (MulAut L) := (Subgroup.socle L).map (MulAut.conj (G := L))
  have hSn : S.Normal := ⟨fun _ hx α ↦ by
    obtain ⟨n, hn, rfl⟩ := Subgroup.mem_map.mp hx
    exact ⟨α n, Subgroup.characteristic_iff_le_comap.mp Subgroup.instCharacteristicSocle α hn,
      (MulAut.mul_conj_mul_inv α n).symm⟩⟩
  have hinj := MulAut.conj_injective_of_isMonolithicNonabelianSocle (L := L)
  have hSne : S ≠ ⊥ := fun hbot ↦
    (Group.IsMonolithicNonabelianSocle.isMinimalNormal_socle (L := L)).ne_bot <|
      eq_bot_iff.mpr fun n hn ↦ Subgroup.mem_bot.mpr <| hinj <|
        (Subgroup.mem_bot.mp (hbot ▸ ⟨n, hn, rfl⟩)).trans (map_one _).symm
  refine ⟨hSn, hSne, fun K hK hKS ↦ ?_⟩
  let K₀ : Subgroup L := K.comap (MulAut.conj (G := L))
  have hK₀_le : K₀ ≤ Subgroup.socle L := fun l hl ↦ by
    obtain ⟨n, hn, hnl⟩ := hKS hl; exact hinj hnl ▸ hn
  have hK₀_norm : K₀.Normal := ⟨fun x hx l ↦ by
    change MulAut.conj (l * x * l⁻¹) ∈ K; rw [map_mul, map_mul, map_inv]; exact hK.conj_mem _ hx _⟩
  rcases (Group.IsMonolithicNonabelianSocle.isMinimalNormal_socle (L := L)).eq_bot_or_eq_self
      hK₀_norm hK₀_le with hbot | hself
  · left; refine eq_bot_iff.mpr fun α hα ↦ ?_
    obtain ⟨n, _, rfl⟩ := hKS hα; simp [Subgroup.mem_bot.mp (hbot ▸ show n ∈ K₀ from hα)]
  · right; refine le_antisymm hKS ?_
    rintro _ ⟨n, hn, rfl⟩; exact show n ∈ K₀ from hself ▸ hn

private lemma le_normal_of_map_conj_socle {K : Subgroup (MulAut L)} (hK : K.Normal) (hne : K ≠ ⊥) :
    (Subgroup.socle L).map (MulAut.conj (G := L)) ≤ K := by
  let S := (Subgroup.socle L).map (MulAut.conj (G := L))
  have hmin := isMinimalNormal_map_conj_socle (L := L); have := hmin.normal
  rcases hmin.eq_bot_or_eq_self (Subgroup.normal_inf_normal K S) inf_le_right with hbot | heq
  · exfalso
    have hcomm : ⁅K, S⁆ = ⊥ := le_bot_iff.mp <| hbot ▸
      le_inf (Subgroup.commutator_le_left K S) (Subgroup.commutator_le_right K S)
    have hleC := Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcomm
    rw [centralizer_map_conj_socle_eq_bot (L := L), le_bot_iff] at hleC; exact hne hleC
  · exact inf_eq_right.mp heq

/-- For finite monolithic `L` with non-abelian socle, `Soc(Aut(L)) = (Soc(L)).map MulAut.conj`. -/
@[simp] theorem MulAut.socle_eq_map_conj_of_isMonolithicNonabelianSocle :
    Subgroup.socle (MulAut L) = (Subgroup.socle L).map (MulAut.conj (G := L)) := by
  have hmin := isMinimalNormal_map_conj_socle (L := L)
  exact le_antisymm (Subgroup.socle_le_iff.mpr fun M hM ↦
      ((hM.eq_bot_or_eq_self hmin.normal (le_normal_of_map_conj_socle hM.normal hM.ne_bot))
        |>.resolve_left hmin.ne_bot).symm.le)
    (Subgroup.le_socle_of_isMinimalNormal hmin)

variable (L) in
/-- If `L` is finite monolithic with non-abelian socle, then so is `MulAut L`. -/
instance MulAut.instIsMonolithicNonabelianSocle :
    Group.IsMonolithicNonabelianSocle (MulAut L) := by
  have hmin := isMinimalNormal_map_conj_socle (L := L)
  have hmon : Group.IsMonolithic (MulAut L) := ⟨ne_bot_of_le_ne_bot hmin.ne_bot
    (Group.le_monolith_iff.mpr fun _ hK hKne ↦ le_normal_of_map_conj_socle hK hKne)⟩
  refine @Group.IsMonolithicNonabelianSocle.mk _ _ hmon fun _ ↦ ?_
  let e : Subgroup.socle L ≃* Subgroup.socle (MulAut L) :=
    ((Subgroup.socle L).equivMapOfInjective _
      MulAut.conj_injective_of_isMonolithicNonabelianSocle).trans
      (MulEquiv.subgroupCongr
        (MulAut.socle_eq_map_conj_of_isMonolithicNonabelianSocle (L := L)).symm)
  exact Group.IsMonolithicNonabelianSocle.not_isMulCommutative_socle (L := L)
    e.symm.surjective.isMulCommutative

end MulAutMonolithic

/-! ### 2. Crown-Based Powers $L_k$ and Automorphism Centralizer $X = C_{\mathrm{Aut}(L)}(L/N)$ -/

namespace Group
section CrownBasedPowerDefs
variable (L : Type*) [Group L]

/-- The **crown-based power** $L_k \le L^k$ consisting of tuples pairwise congruent modulo
`Subgroup.socle L`. -/
def crownBasedPower (k : ℕ) : Subgroup (Fin k → L) where
  carrier := {f | ∀ i j : Fin k,
    QuotientGroup.mk (s := Subgroup.socle L) (f i) = QuotientGroup.mk (f j)}
  one_mem' _ _ := rfl
  mul_mem' hf hg i j := by simp only [Pi.mul_apply, QuotientGroup.mk_mul, hf i j, hg i j]
  inv_mem' hf i j := by simp only [Pi.inv_apply, QuotientGroup.mk_inv, hf i j]

/-- Definitional carrier formula for `Group.crownBasedPower`. -/
theorem crownBasedPower_def (k : ℕ) :
    (crownBasedPower L k : Set (Fin k → L)) =
      {f | ∀ i j : Fin k,
        QuotientGroup.mk (s := Subgroup.socle L) (f i) = QuotientGroup.mk (f j)} := rfl

@[simp, grind =] theorem mem_crownBasedPower_iff {k : ℕ} {f : Fin k → L} :
    f ∈ crownBasedPower L k ↔
      ∀ i j : Fin k, QuotientGroup.mk (s := Subgroup.socle L) (f i) = QuotientGroup.mk (f j) :=
  Iff.rfl

/-- Coordinate projection `L_k →* L` onto coordinate `j : Fin k`. -/
def crownBasedPowerProj (k : ℕ) (j : Fin k) : crownBasedPower L k →* L :=
  (Pi.evalMonoidHom (fun _ : Fin k ↦ L) j).comp (crownBasedPower L k).subtype

/-- Definitional formula for `Group.crownBasedPowerProj`. -/
theorem crownBasedPowerProj_def (k : ℕ) (j : Fin k) :
    crownBasedPowerProj L k j =
      (Pi.evalMonoidHom (fun _ : Fin k ↦ L) j).comp (crownBasedPower L k).subtype := rfl

@[simp, grind =] theorem crownBasedPowerProj_apply {k : ℕ} (j : Fin k) (x : crownBasedPower L k) :
    crownBasedPowerProj L k j x = x.1 j := rfl

/-- Every coordinate projection `crownBasedPowerProj L k j` is surjective. -/
theorem crownBasedPowerProj_surjective (k : ℕ) (j : Fin k) :
    Function.Surjective (crownBasedPowerProj L k j) := fun a ↦ ⟨⟨fun _ ↦ a, fun _ _ ↦ rfl⟩, rfl⟩

/-- The normal base subgroup $N^k \le L_k$ of elements whose coordinates all lie in
`Subgroup.socle L`. -/
def crownBasedPowerSocle (k : ℕ) : Subgroup (crownBasedPower L k) where
  carrier := {x | ∀ j : Fin k, x.1 j ∈ Subgroup.socle L}
  one_mem' _ := one_mem _
  mul_mem' hx hy j := mul_mem (hx j) (hy j)
  inv_mem' hx j := inv_mem (hx j)

/-- Definitional carrier formula for `Group.crownBasedPowerSocle`. -/
theorem crownBasedPowerSocle_def (k : ℕ) :
    (crownBasedPowerSocle L k : Set (crownBasedPower L k)) =
      {x | ∀ j : Fin k, x.1 j ∈ Subgroup.socle L} := rfl

@[simp, grind =] theorem mem_crownBasedPowerSocle_iff {k : ℕ} {x : crownBasedPower L k} :
    x ∈ crownBasedPowerSocle L k ↔ ∀ j : Fin k, x.1 j ∈ Subgroup.socle L := Iff.rfl

/-- `Group.crownBasedPowerSocle L k` is normal in `Group.crownBasedPower L k`. -/
instance instNormalCrownBasedPowerSocle (k : ℕ) : (crownBasedPowerSocle L k).Normal :=
  ⟨fun x hx y j ↦ (Subgroup.instNormalSocle (G := L)).conj_mem (x.1 j) (hx j) (y.1 j)⟩

/-- Canonical isomorphism `crownBasedPowerSocle L k ≃* (Fin k → Subgroup.socle L)`. -/
def crownBasedPowerSocleMulEquiv (k : ℕ) :
    crownBasedPowerSocle L k ≃* (Fin k → Subgroup.socle L) where
  toFun x j := ⟨x.1.1 j, x.2 j⟩
  invFun m := ⟨⟨fun j ↦ (m j : L), fun i j ↦ by
    rw [(QuotientGroup.eq_one_iff _).mpr (m i).2, (QuotientGroup.eq_one_iff _).mpr (m j).2]⟩,
    fun j ↦ (m j).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem crownBasedPowerSocleMulEquiv_apply_coe {k : ℕ}
    (x : crownBasedPowerSocle L k) (j : Fin k) :
    (crownBasedPowerSocleMulEquiv L k x j : L) = x.1.1 j := rfl

@[simp, grind =] theorem crownBasedPowerSocleMulEquiv_symm_apply_coe {k : ℕ}
    (m : Fin k → Subgroup.socle L) (j : Fin k) :
    ((crownBasedPowerSocleMulEquiv L k).symm m : crownBasedPower L k).1 j = (m j : L) := rfl

/-- Crown-based power constructor $a \circ m = (a m_1, \dots, a m_k) \in L_k$ for $a \in L$ and
$m \in \mathrm{Soc}(L)^k$. -/
def crownBasedPowerMk {k : ℕ} (a : L) (m : Fin k → Subgroup.socle L) : crownBasedPower L k :=
  ⟨fun j ↦ a * (m j : L), fun i j ↦ by
    simp only [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff _).mpr (m i).2,
      (QuotientGroup.eq_one_iff _).mpr (m j).2, mul_one]⟩

/-- Definitional formula for `Group.crownBasedPowerMk`. -/
theorem crownBasedPowerMk_def {k : ℕ} (a : L) (m : Fin k → Subgroup.socle L) :
    (crownBasedPowerMk L a m).1 = fun j ↦ a * (m j : L) := rfl

@[simp, grind =] theorem crownBasedPowerMk_apply {k : ℕ} (a : L)
    (m : Fin k → Subgroup.socle L) (j : Fin k) :
    (crownBasedPowerMk L a m).1 j = a * (m j : L) := rfl

@[simp] theorem crownBasedPowerMk_one_one {k : ℕ} :
    crownBasedPowerMk L (1 : L) (1 : Fin k → Subgroup.socle L) = 1 := by ext j; simp

/-- Multiplication law for `Group.crownBasedPowerMk`. -/
theorem crownBasedPowerMk_mul {k : ℕ} (a b : L) (m₁ m₂ : Fin k → Subgroup.socle L) :
    crownBasedPowerMk L a m₁ * crownBasedPowerMk L b m₂ =
      crownBasedPowerMk L (a * b)
        (fun j ↦ ⟨b⁻¹ * (m₁ j : L) * b,
          (Subgroup.instNormalSocle (G := L)).conj_mem' _ (m₁ j).2 b⟩ * m₂ j) := by
  ext j; change a * (m₁ j : L) * (b * (m₂ j : L)) = a * b * (b⁻¹ * (m₁ j : L) * b * (m₂ j : L))
  group

/-- Conjugation of `crownBasedPowerMk L a m` by a socle-tuple element `(1 ∘ ν)`. -/
theorem crownBasedPowerMk_conj {k : ℕ} (a : L) (m ν : Fin k → Subgroup.socle L) :
    crownBasedPowerMk L 1 ν * crownBasedPowerMk L a m * (crownBasedPowerMk L 1 ν)⁻¹ =
      crownBasedPowerMk L a
        (fun j ↦ ⟨a⁻¹ * (ν j : L) * a,
          (Subgroup.instNormalSocle (G := L)).conj_mem' _ (ν j).2 a⟩ * m j * (ν j)⁻¹) := by
  ext j
  change (1 * (ν j : L)) * (a * (m j : L)) * (1 * (ν j : L))⁻¹ =
    a * (a⁻¹ * (ν j : L) * a * (m j : L) * (ν j : L)⁻¹)
  group

/-- Restriction homomorphism `L_δ →* L_η` onto the first `η` coordinates (`η ≤ δ`). -/
def crownBasedPowerRestrict {η δ : ℕ} (hη : η ≤ δ) :
    crownBasedPower L δ →* crownBasedPower L η where
  toFun x := ⟨fun j ↦ x.1 (Fin.castLE hη j), fun i j ↦ x.2 (Fin.castLE hη i) (Fin.castLE hη j)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Definitional formula for `Group.crownBasedPowerRestrict`. -/
theorem crownBasedPowerRestrict_def {η δ : ℕ} (hη : η ≤ δ) (x : crownBasedPower L δ) :
    (crownBasedPowerRestrict L hη x).1 = fun j ↦ x.1 (Fin.castLE hη j) := rfl

@[simp, grind =] theorem crownBasedPowerRestrict_apply {η δ : ℕ} (hη : η ≤ δ)
    (x : crownBasedPower L δ) (j : Fin η) :
    (crownBasedPowerRestrict L hη x).1 j = x.1 (Fin.castLE hη j) := rfl

/-- `crownBasedPowerRestrict L hη` is surjective for every `η ≤ δ`. -/
theorem crownBasedPowerRestrict_surjective {η δ : ℕ} (hη : η ≤ δ) :
    Function.Surjective (crownBasedPowerRestrict L hη) := by
  rcases Nat.eq_zero_or_pos η with rfl | hpos
  · exact fun y ↦ ⟨1, Subtype.ext (funext fun j ↦ Fin.elim0 j)⟩
  · intro y; let j₀ : Fin η := ⟨0, hpos⟩
    let f : Fin δ → L := fun k ↦ if hk : k.1 < η then y.1 ⟨k.1, hk⟩ else y.1 j₀
    have hf : ∀ k : Fin δ,
        QuotientGroup.mk (s := Subgroup.socle L) (f k) = QuotientGroup.mk (y.1 j₀) := fun k ↦ by
      dsimp only [f]; split_ifs with hk; exacts [y.2 ⟨k.1, hk⟩ j₀, rfl]
    exact ⟨⟨f, fun k₁ k₂ ↦ (hf k₁).trans (hf k₂).symm⟩,
      Subtype.ext (funext fun j ↦ by simp [f, j.2])⟩

@[simp] theorem crownBasedPowerRestrict_crownBasedPowerMk {η δ : ℕ} (hη : η ≤ δ) (a : L)
    (m : Fin δ → Subgroup.socle L) :
    crownBasedPowerRestrict L hη (crownBasedPowerMk L a m) =
      crownBasedPowerMk L a (fun j ↦ m (Fin.castLE hη j)) := rfl

/-- `crownBasedPowerRestrict` maps `crownBasedPowerSocle L δ` onto `crownBasedPowerSocle L η`. -/
theorem crownBasedPowerRestrict_maps_socle {η δ : ℕ} (hη : η ≤ δ) :
    (crownBasedPowerSocle L δ).map (crownBasedPowerRestrict L hη) = crownBasedPowerSocle L η := by
  refine le_antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩ j; exact hx (Fin.castLE hη j)
  · let f : Fin δ → L := fun k ↦ if hk : k.1 < η then y.1 ⟨k.1, hk⟩ else 1
    have hf : ∀ k : Fin δ, f k ∈ Subgroup.socle L := fun k ↦ by
      dsimp only [f]; split_ifs with hk; exacts [hy ⟨k.1, hk⟩, one_mem _]
    exact ⟨⟨f, fun k₁ k₂ ↦ by
      rw [(QuotientGroup.eq_one_iff _).mpr (hf k₁), (QuotientGroup.eq_one_iff _).mpr (hf k₂)]⟩,
      hf, Subtype.ext (funext fun j ↦ by simp [f, j.2])⟩

/-- Single-coordinate embedding of `Subgroup.socle L` into `crownBasedPower L k` at coordinate
`j : Fin k`. -/
def crownSocleSingle {k : ℕ} (j : Fin k) :
    Subgroup.socle L →* crownBasedPower L k where
  toFun n := ⟨Pi.mulSingle (M := fun _ : Fin k ↦ L) j (n : L), fun i₁ i₂ ↦ by
    have hmem : ∀ r : Fin k, Pi.mulSingle (M := fun _ : Fin k ↦ L) j (n : L) r ∈
        Subgroup.socle L := fun r ↦ by
      by_cases hr : r = j
      · subst hr; rw [Pi.mulSingle_eq_same]; exact n.2
      · rw [Pi.mulSingle_eq_of_ne hr]; exact one_mem _
    rw [(QuotientGroup.eq_one_iff _).mpr (hmem i₁), (QuotientGroup.eq_one_iff _).mpr (hmem i₂)]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' _ _ := Subtype.ext (by simp [Pi.mulSingle_mul])

/-- Definitional formula for `Group.crownSocleSingle`. -/
theorem crownSocleSingle_def {k : ℕ} (j : Fin k) (n : Subgroup.socle L) :
    (crownSocleSingle L j n).1 = Pi.mulSingle (M := fun _ : Fin k ↦ L) j (n : L) := rfl

@[simp, grind =] theorem crownSocleSingle_apply {k : ℕ} (j : Fin k)
    (n : Subgroup.socle L) (r : Fin k) :
    (crownSocleSingle L j n).1 r = Pi.mulSingle (M := fun _ : Fin k ↦ L) j (n : L) r := rfl

/-- `Group.crownSocleSingle L j` is injective for every `j : Fin k`. -/
theorem crownSocleSingle_injective {k : ℕ} (j : Fin k) :
    Function.Injective (crownSocleSingle L j) := fun _ _ hxy ↦ Subtype.ext <| by
  simpa using congr_fun (congr_arg Subtype.val hxy) j

/-- The subgroup $X = C_{\mathrm{Aut}(L)}(L / \mathrm{Soc}(L))$ of automorphisms acting trivially
on `L ⧸ Subgroup.socle L`. -/
def autCentralizingQuotientSocle : Subgroup (MulAut L) where
  carrier := {γ : MulAut L | ∀ l : L, l⁻¹ * γ l ∈ Subgroup.socle L}
  one_mem' _ := by simp
  mul_mem' {α β} hα hβ l := by
    change l⁻¹ * α (β l) ∈ Subgroup.socle L
    have h1 : l⁻¹ * α (β l) = (l⁻¹ * β l) * ((β l)⁻¹ * α (β l)) := by group
    rw [h1]; exact mul_mem (hβ l) (hα (β l))
  inv_mem' {α} hα l := by
    change l⁻¹ * α.symm l ∈ Subgroup.socle L
    have h1 : l⁻¹ * α.symm l = ((α.symm l)⁻¹ * α (α.symm l))⁻¹ := by rw [α.apply_symm_apply]; group
    rw [h1]; exact inv_mem (hα (α.symm l))

/-- Definitional carrier formula for `Group.autCentralizingQuotientSocle`. -/
theorem autCentralizingQuotientSocle_def :
    (autCentralizingQuotientSocle L : Set (MulAut L)) =
      {γ : MulAut L | ∀ l : L, l⁻¹ * γ l ∈ Subgroup.socle L} := rfl

@[simp, grind =] theorem mem_autCentralizingQuotientSocle_iff {γ : MulAut L} :
    γ ∈ autCentralizingQuotientSocle L ↔ ∀ l : L, l⁻¹ * γ l ∈ Subgroup.socle L := Iff.rfl

/-- `autCentralizingQuotientSocle L` equals `(MulAut.mapQuotient (Subgroup.socle L)).ker`. -/
theorem autCentralizingQuotientSocle_eq_ker_mapQuotient :
    autCentralizingQuotientSocle L = (MulAut.mapQuotient (Subgroup.socle L)).ker := by
  ext γ; rw [mem_autCentralizingQuotientSocle_iff, MulAut.mem_ker_mapQuotient_iff_inv_mul_mem]

/-- Inner conjugation by any `n ∈ Subgroup.socle L` belongs to `autCentralizingQuotientSocle L`. -/
theorem conj_mem_autCentralizingQuotientSocle {n : L} (hn : n ∈ Subgroup.socle L) :
    MulAut.conj n ∈ autCentralizingQuotientSocle L := fun l ↦ by
  have heq : l⁻¹ * MulAut.conj n l = (l⁻¹ * n * l) * n⁻¹ := by simp [MulAut.conj_apply]; group
  rw [heq]; exact mul_mem ((Subgroup.instNormalSocle (G := L)).conj_mem' n hn l) (inv_mem hn)

/-- Every `γ ∈ autCentralizingQuotientSocle L` maps `Subgroup.socle L` onto itself. -/
theorem autCentralizingQuotientSocle_maps_socle (γ : autCentralizingQuotientSocle L) :
    (Subgroup.socle L).map (γ.1 : L →* L) = Subgroup.socle L :=
  Subgroup.characteristic_iff_map_eq.mp Subgroup.instCharacteristicSocle γ.1

/-- Generating socle-perturbation tuples $\Omega = \{n \in N^t \mid \langle a_i n_i \rangle = L\}$
associated to `a : Fin t → L`. -/
def crownGenTuples {t : ℕ} (a : Fin t → L) : Type _ :=
  {n : Fin t → Subgroup.socle L //
    Subgroup.closure (Set.range fun i : Fin t ↦ a i * (n i : L)) = ⊤}

/-- Maximum crown-based power rank $\delta(L, t) = \sup \{k \in \mathbb{N} \mid L_k \text{ is }
t\text{-generated}\}$. -/
noncomputable def crownBasedPowerMaxRank (t : ℕ) : ℕ :=
  sSup {k : ℕ | IsDGenerated (crownBasedPower L k) t}

/-- Definitional formula for `Group.crownBasedPowerMaxRank`. -/
theorem crownBasedPowerMaxRank_def (t : ℕ) :
    crownBasedPowerMaxRank L t = sSup {k : ℕ | IsDGenerated (crownBasedPower L k) t} := rfl

end CrownBasedPowerDefs

section CrownSocleAndAction
variable {L : Type*} [Group L]

/-- Action of `Group.autCentralizingQuotientSocle L` on `Group.crownGenTuples L a` via
`(a i) * ((γ • n).1 i) = γ (a i * n.1 i)`. -/
instance instMulActionAutCentralizingCrownGenTuples {t : ℕ} (a : Fin t → L) :
    MulAction (autCentralizingQuotientSocle L) (crownGenTuples L a) where
  smul γ n := ⟨fun i ↦ ⟨(a i)⁻¹ * γ.1 (a i * (n.1 i : L)), by
      have h1 : (a i)⁻¹ * γ.1 (a i * (n.1 i : L)) =
          ((a i)⁻¹ * γ.1 (a i)) * γ.1 (n.1 i : L) := by simp [map_mul, mul_assoc]
      rw [h1]
      exact mul_mem ((mem_autCentralizingQuotientSocle_iff L).mp γ.2 (a i))
        (Subgroup.characteristic_iff_le_comap.mp Subgroup.instCharacteristicSocle γ.1
          (n.1 i).2)⟩, by
    have heq : (Set.range fun i : Fin t ↦ a i * ((a i)⁻¹ * γ.1 (a i * (n.1 i : L)))) =
        (γ.1 : L →* L) '' (Set.range fun i : Fin t ↦ a i * (n.1 i : L)) := by
      ext x; simp only [Set.mem_range, Set.mem_image]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨a i * (n.1 i : L), ⟨i, rfl⟩, by simpa using hi⟩,
        fun ⟨_, ⟨i, rfl⟩, hx⟩ ↦ ⟨i, by simpa using hx⟩⟩
    rw [heq, ← MonoidHom.map_closure, n.2, Subgroup.map_top_of_surjective _ γ.1.surjective]⟩
  one_smul n := Subtype.ext <| funext fun i ↦ Subtype.ext <| by
    change (a i)⁻¹ * (1 : MulAut L) (a i * (n.1 i : L)) = (n.1 i : L); simp
  mul_smul γ₁ γ₂ n := Subtype.ext <| funext fun i ↦ Subtype.ext <| by
    change (a i)⁻¹ * (γ₁.1 * γ₂.1) (a i * (n.1 i : L)) =
      (a i)⁻¹ * γ₁.1 (a i * ((a i)⁻¹ * γ₂.1 (a i * (n.1 i : L))))
    simp

@[simp, grind =] theorem crownGenTuples_mul_smul_coe {t : ℕ} {a : Fin t → L}
    (γ : autCentralizingQuotientSocle L) (n : crownGenTuples L a) (i : Fin t) :
    a i * (((γ • n).1 i : Subgroup.socle L) : L) = γ.1 (a i * (n.1 i : L)) :=
  mul_inv_cancel_left (a i) _

/-- The action of `autCentralizingQuotientSocle L` on `crownGenTuples L a` is **free**
(`IsCancelSMul`). -/
instance instIsCancelSMulAutCentralizingCrownGenTuples {t : ℕ} (a : Fin t → L) :
    IsCancelSMul (autCentralizingQuotientSocle L) (crownGenTuples L a) where
  left_cancel' γ _ _ h := by simpa using congr_arg (γ⁻¹ • ·) h
  right_cancel' γ₁ γ₂ n h := by
    apply Subtype.ext; apply MulEquiv.ext
    have hsub : Subgroup.closure (Set.range fun i : Fin t ↦ a i * (n.1 i : L)) ≤
        MonoidHom.eqLocus (γ₁.1 : L →* L) (γ₂.1 : L →* L) := by
      rw [Subgroup.closure_le]; rintro _ ⟨i, rfl⟩
      change γ₁.1 (a i * (n.1 i : L)) = γ₂.1 (a i * (n.1 i : L))
      rw [← crownGenTuples_mul_smul_coe γ₁ n i, ← crownGenTuples_mul_smul_coe γ₂ n i, h]
    rw [n.2, top_le_iff] at hsub
    exact fun x ↦ SetLike.ext_iff.mp hsub x |>.mpr (Subgroup.mem_top x)

/-- Every element `x : crownBasedPower L k` with `1 ≤ k` has the form `crownBasedPowerMk L a m`. -/
theorem exists_eq_crownBasedPowerMk {k : ℕ} (hk : 1 ≤ k) (x : crownBasedPower L k) :
    ∃ (a : L) (m : Fin k → Subgroup.socle L), x = crownBasedPowerMk L a m := by
  let j₀ : Fin k := ⟨0, hk⟩
  exact ⟨x.1 j₀, fun j ↦ ⟨(x.1 j₀)⁻¹ * x.1 j, QuotientGroup.eq.mp (x.2 j₀ j)⟩, by ext j; simp⟩

/-- For finite monolithic `L` with non-abelian socle, the `j`-th coordinate socle subgroup
`(crownSocleSingle L j).range` is minimal normal in `crownBasedPower L k`. -/
theorem isMinimalNormal_range_crownSocleSingle [Finite L] [IsMonolithicNonabelianSocle L]
    {k : ℕ} (j : Fin k) : PaperLib.Subgroup.IsMinimalNormal ((crownSocleSingle L j).range) := by
  let S := (crownSocleSingle L j).range
  have hSn : S.Normal := ⟨fun _ hx y ↦ by
    obtain ⟨n, rfl⟩ := hx
    refine ⟨⟨y.1 j * (n : L) * (y.1 j)⁻¹,
      (Subgroup.instNormalSocle (G := L)).conj_mem n.1 n.2 (y.1 j)⟩,
      Subtype.ext <| funext fun r ↦ ?_⟩
    change Pi.mulSingle (M := fun _ : Fin k ↦ L) j (y.1 j * (n : L) * (y.1 j)⁻¹) r =
      y.1 r * Pi.mulSingle (M := fun _ : Fin k ↦ L) j (n : L) r * (y.1 r)⁻¹
    by_cases hr : r = j
    · subst hr; simp
    · rw [Pi.mulSingle_eq_of_ne hr, Pi.mulSingle_eq_of_ne hr, mul_one, mul_inv_cancel]⟩
  have hSne : S ≠ ⊥ := fun hbot ↦ by
    obtain ⟨n, hn, hn1⟩ := (Subgroup.socle L).bot_or_exists_ne_one.resolve_left
      (IsMonolithicNonabelianSocle.isMinimalNormal_socle (L := L)).ne_bot
    have hmem : crownSocleSingle L j ⟨n, hn⟩ ∈ S := ⟨⟨n, hn⟩, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    exact hn1 (by simpa using congr_fun (congr_arg Subtype.val hmem) j)
  refine ⟨hSn, hSne, fun K hK hKS ↦ ?_⟩
  let K₀ : Subgroup L := (K.comap (crownSocleSingle L j)).map (Subgroup.socle L).subtype
  have hK₀_norm : K₀.Normal := ⟨fun _ hx l ↦ by
    obtain ⟨n, hnK, rfl⟩ := Subgroup.mem_map.mp hx
    refine Subgroup.mem_map.mpr
      ⟨⟨l * n.1 * l⁻¹, (Subgroup.instNormalSocle (G := L)).conj_mem n.1 n.2 l⟩, ?_, rfl⟩
    change crownSocleSingle L j ⟨l * n.1 * l⁻¹, _⟩ ∈ K
    let y : crownBasedPower L k := ⟨fun _ ↦ l, fun _ _ ↦ rfl⟩
    have heq : crownSocleSingle L j ⟨l * n.1 * l⁻¹,
        (Subgroup.instNormalSocle (G := L)).conj_mem n.1 n.2 l⟩ =
        y * crownSocleSingle L j n * y⁻¹ := Subtype.ext <| funext fun r ↦ by
      change Pi.mulSingle (M := fun _ : Fin k ↦ L) j (l * n.1 * l⁻¹) r =
        l * Pi.mulSingle (M := fun _ : Fin k ↦ L) j n.1 r * l⁻¹
      by_cases hr : r = j
      · subst hr; simp
      · rw [Pi.mulSingle_eq_of_ne hr, Pi.mulSingle_eq_of_ne hr, mul_one, mul_inv_cancel]
    rw [heq]; exact hK.conj_mem _ hnK y⟩
  rcases (IsMonolithicNonabelianSocle.isMinimalNormal_socle (L := L)).eq_bot_or_eq_self
      hK₀_norm (Subgroup.map_subtype_le _) with hbot | hself
  · left; refine eq_bot_iff.mpr fun x hx ↦ ?_
    obtain ⟨n, rfl⟩ := hKS hx
    have hn1 : n = 1 := Subtype.ext
      (Subgroup.mem_bot.mp (hbot ▸ show (n : L) ∈ K₀ from ⟨n, hx, rfl⟩))
    simp [hn1]
  · right; refine le_antisymm hKS ?_
    rintro _ ⟨n, rfl⟩; have hnK₀ : (n : L) ∈ K₀ := by rw [hself]; exact n.2
    obtain ⟨n', hn'K, hn'eq⟩ := Subgroup.mem_map.mp hnK₀; exact (Subtype.ext hn'eq : n' = n) ▸ hn'K

/-- Any element `x ∈ crownBasedPowerSocle L k` whose support coordinates `j` (`x.1 j ≠ 1`) all
satisfy `(crownSocleSingle L j).range ≤ H` belongs to `H`. -/
theorem mem_of_forall_range_crownSocleSingle_le {k : ℕ}
    {H : Subgroup (crownBasedPower L k)} {x : crownBasedPower L k}
    (hx : x ∈ crownBasedPowerSocle L k)
    (hsupp : ∀ j : Fin k, x.1 j ≠ 1 → (crownSocleSingle L j).range ≤ H) : x ∈ H := by
  suffices ∀ (s : Finset (Fin k)) (y : crownBasedPower L k),
      y ∈ crownBasedPowerSocle L k →
      (∀ j : Fin k, y.1 j ≠ 1 → (crownSocleSingle L j).range ≤ H) →
      (∀ j ∉ s, y.1 j = 1) → y ∈ H from
    this Finset.univ x hx hsupp fun _ h ↦ absurd (Finset.mem_univ _) h
  intro s; induction s using Finset.induction_on with
  | empty =>
    intro y _ _ hs
    exact (Subtype.ext (funext fun j ↦ hs j (Finset.notMem_empty j)) : y = 1) ▸ one_mem H
  | insert a s _ ih =>
    intro y hy hle hs; by_cases hya : y.1 a = 1
    · exact ih y hy hle fun j hj ↦ if hja : j = a then hja ▸ hya
        else hs j fun hm ↦ (Finset.mem_insert.mp hm).elim hja hj
    · let u := crownSocleSingle L a ⟨y.1 a, hy a⟩
      have huH : u ∈ H := hle a hya (Set.mem_range_self _)
      have hu_soc : u ∈ crownBasedPowerSocle L k := fun r ↦ by
        change Pi.mulSingle (M := fun _ : Fin k ↦ L) a (y.1 a) r ∈ Subgroup.socle L
        by_cases hr : r = a
        · subst hr; rw [Pi.mulSingle_eq_same]; exact hy r
        · rw [Pi.mulSingle_eq_of_ne hr]; exact one_mem _
      have hz_le : ∀ j : Fin k, (u⁻¹ * y).1 j ≠ 1 → (crownSocleSingle L j).range ≤ H :=
        fun j hj ↦ hle j fun hyj ↦ hj <| by
          change (Pi.mulSingle (M := fun _ : Fin k ↦ L) a (y.1 a) j)⁻¹ * y.1 j = 1
          by_cases hja : j = a
          · subst hja; rw [Pi.mulSingle_eq_same, inv_mul_cancel]
          · rw [Pi.mulSingle_eq_of_ne hja, inv_one, one_mul]; exact hyj
      have hz_supp : ∀ j ∉ s, (u⁻¹ * y).1 j = 1 := fun j hj ↦ by
        change (Pi.mulSingle (M := fun _ : Fin k ↦ L) a (y.1 a) j)⁻¹ * y.1 j = 1
        by_cases hja : j = a
        · subst hja; rw [Pi.mulSingle_eq_same, inv_mul_cancel]
        · rw [Pi.mulSingle_eq_of_ne hja, inv_one, one_mul]
          exact hs j fun hm ↦ (Finset.mem_insert.mp hm).elim hja hj
      simpa only [mul_inv_cancel_left] using
        mul_mem huH (ih (u⁻¹ * y) (mul_mem (inv_mem hu_soc) hy) hz_le hz_supp)

private lemma exists_eq_range_crownSocleSingle_of_isMinimalNormal [Finite L]
    [IsMonolithicNonabelianSocle L] {k : ℕ} {M : Subgroup (crownBasedPower L k)}
    (hM : PaperLib.Subgroup.IsMinimalNormal M) : ∃ j : Fin k, M = (crownSocleSingle L j).range := by
  have := hM.normal; obtain ⟨x, hxM, hx1⟩ := M.bot_or_exists_ne_one.resolve_left hM.ne_bot
  obtain ⟨j, hxj⟩ : ∃ j : Fin k, x.1 j ≠ 1 := by
    by_contra! hall; exact hx1 (Subtype.ext (funext hall))
  refine ⟨j, ?_⟩; obtain ⟨m, hnc⟩ : ∃ m : Subgroup.socle L, ¬ Commute (x.1 j) (m : L) := by
    by_contra! hc
    have hcent : x.1 j ∈ Subgroup.centralizer (Subgroup.socle L : Set L) :=
      Subgroup.mem_centralizer_iff.mpr fun s hs ↦ (hc ⟨s, hs⟩).symm
    rw [IsMonolithicNonabelianSocle.centralizer_socle_eq_bot, Subgroup.mem_bot] at hcent
    exact hxj hcent
  have hSj := isMinimalNormal_range_crownSocleSingle (L := L) j; have := hSj.normal
  have hm : crownSocleSingle L j m ∈ (crownSocleSingle L j).range := Set.mem_range_self m
  have hmem : ⁅x, crownSocleSingle L j m⁆ ∈ M ⊓ (crownSocleSingle L j).range :=
    ⟨Subgroup.commutator_le_left M _ (Subgroup.commutator_mem_commutator hxM hm),
     Subgroup.commutator_le_right M _ (Subgroup.commutator_mem_commutator hxM hm)⟩
  have hne : M ⊓ (crownSocleSingle L j).range ≠ ⊥ := fun hbot ↦ by
    have h1 : ⁅x, crownSocleSingle L j m⁆ = 1 := Subgroup.mem_bot.mp (hbot ▸ hmem)
    have h1j : ⁅x.1 j, (m : L)⁆ = 1 := by
      simpa [commutatorElement_def] using congr_fun (congr_arg Subtype.val h1) j
    exact hnc (commutatorElement_eq_one_iff_mul_comm.mp h1j)
  have hinfN := Subgroup.normal_inf_normal M (crownSocleSingle L j).range
  exact ((hM.eq_bot_or_eq_self hinfN inf_le_left).resolve_left hne).symm.trans
    ((hSj.eq_bot_or_eq_self hinfN inf_le_right).resolve_left hne)

/-- For a finite monolithic group `L` with non-abelian socle, the socle of `crownBasedPower L k`
equals `crownBasedPowerSocle L k` ($= N^k$). -/
@[simp] theorem crownBasedPowerSocle_eq_socle [Finite L] [IsMonolithicNonabelianSocle L] (k : ℕ) :
    crownBasedPowerSocle L k = Subgroup.socle (crownBasedPower L k) := by
  refine le_antisymm (fun x hx ↦ mem_of_forall_range_crownSocleSingle_le hx fun j _ ↦
      Subgroup.le_socle_of_isMinimalNormal (isMinimalNormal_range_crownSocleSingle j))
    (Subgroup.socle_le_iff.mpr fun M hM ↦ ?_)
  obtain ⟨j, rfl⟩ := exists_eq_range_crownSocleSingle_of_isMinimalNormal hM
  rintro _ ⟨n, rfl⟩ r; change Pi.mulSingle (M := fun _ : Fin k ↦ L) j (n : L) r ∈ Subgroup.socle L
  by_cases hr : r = j
  · subst hr; rw [Pi.mulSingle_eq_same]; exact n.2
  · rw [Pi.mulSingle_eq_of_ne hr]; exact one_mem _

end CrownSocleAndAction

/-! ### 3. Dalla Volta–Lucchini Criterion and Wreath Transitivity -/

section DallaVoltaLucchini
variable {L : Type*} [Group L] [Finite L] [IsMonolithicNonabelianSocle L]

private lemma exists_eq_ker_crownBasedPowerProj_of_quotient_mulEquiv {k : ℕ}
    (K : Subgroup (crownBasedPower L k)) [K.Normal] (e : crownBasedPower L k ⧸ K ≃* L) :
    ∃ j₀ : Fin k, K = (crownBasedPowerProj L k j₀).ker := by
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · have : Subsingleton (crownBasedPower L 0) :=
        ⟨fun x y ↦ Subtype.ext (funext fun j ↦ Fin.elim0 j)⟩
      have : Subsingleton (crownBasedPower L 0 ⧸ K) := (QuotientGroup.mk'_surjective K).subsingleton
      exact absurd e.symm.injective.subsingleton (not_subsingleton L)
    · exact hpos
  have hex : ∃ j₀ : Fin k, ¬ (crownSocleSingle L j₀).range ≤ K := by
    by_contra! hall
    have hsoc_le : crownBasedPowerSocle L k ≤ K :=
      fun x hx ↦ mem_of_forall_range_crownSocleSingle_le hx fun j _ ↦ hall j
    let j₀ : Fin k := ⟨0, hk⟩
    let q : crownBasedPower L k →* L ⧸ Subgroup.socle L :=
      (QuotientGroup.mk' (Subgroup.socle L)).comp (crownBasedPowerProj L k j₀)
    have hker_q : q.ker = crownBasedPowerSocle L k := by
      ext x; simp only [MonoidHom.mem_ker, q, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff, crownBasedPowerProj_apply, mem_crownBasedPowerSocle_iff]
      exact ⟨fun hx0 j ↦ (QuotientGroup.eq_one_iff _).mp ((x.2 j j₀).trans
        ((QuotientGroup.eq_one_iff _).mpr hx0)), fun hx ↦ hx j₀⟩
    have hq_surj :=
      (QuotientGroup.mk'_surjective (Subgroup.socle L)).comp (crownBasedPowerProj_surjective L k j₀)
    have hidx_K : K.index = Nat.card L := Subgroup.index_eq_card K ▸ Nat.card_congr e.toEquiv
    have hle_idx : K.index ≤ (crownBasedPowerSocle L k).index := by
      nlinarith [Subgroup.index_mul_card K, Subgroup.index_mul_card (crownBasedPowerSocle L k),
        Subgroup.card_le_of_le hsoc_le, Nat.card_pos (α := crownBasedPowerSocle L k)]
    have hidx_soc : (crownBasedPowerSocle L k).index = Nat.card (L ⧸ Subgroup.socle L) := by
      rw [← hker_q, Subgroup.index_ker]
      exact Nat.card_congr (Equiv.ofBijective Subtype.val ⟨Subtype.val_injective,
        fun y ↦ let ⟨x, hx⟩ := hq_surj y; ⟨⟨q x, Set.mem_range_self x⟩, hx⟩⟩)
    have : Nontrivial (Subgroup.socle L) := (Subgroup.nontrivial_iff_ne_bot _).mpr
      (IsMonolithicNonabelianSocle.isMinimalNormal_socle (L := L)).ne_bot
    have hlt_soc : 1 < Nat.card (Subgroup.socle L) := Finite.one_lt_card
    have hmulL := Subgroup.card_mul_index (Subgroup.socle L)
    rw [Subgroup.index_eq_card] at hmulL; rw [hidx_K, hidx_soc] at hle_idx
    nlinarith [Nat.card_pos (α := L ⧸ Subgroup.socle L)]
  obtain ⟨j₀, hj₀⟩ := hex; refine ⟨j₀, ?_⟩
  have hQ : IsMonolithicNonabelianSocle (crownBasedPower L k ⧸ K) :=
    e.isMonolithicNonabelianSocle_iff.mpr inferInstance
  let S₀ := (crownSocleSingle L j₀).range
  have hS₀_min := isMinimalNormal_range_crownSocleSingle (L := L) j₀
  have hall_other : ∀ j : Fin k, j ≠ j₀ → (crownSocleSingle L j).range ≤ K := fun j hj ↦ by
    by_contra hnot; let Sj := (crownSocleSingle L j).range
    have hSj_min := isMinimalNormal_range_crownSocleSingle (L := L) j
    let π := QuotientGroup.mk' K; have hπ_surj := QuotientGroup.mk'_surjective K
    have := Subgroup.Normal.map hS₀_min.normal π hπ_surj
    have := Subgroup.Normal.map hSj_min.normal π hπ_surj
    have hN₀_ne : S₀.map π ≠ ⊥ := fun hb ↦ hj₀ fun x hx ↦
      (QuotientGroup.eq_one_iff x).mp (Subgroup.mem_bot.mp (hb ▸ Subgroup.mem_map_of_mem π hx))
    have hNj_ne : Sj.map π ≠ ⊥ := fun hb ↦ hnot fun x hx ↦
      (QuotientGroup.eq_one_iff x).mp (Subgroup.mem_bot.mp (hb ▸ Subgroup.mem_map_of_mem π hx))
    have hcomm_S : ⁅S₀, Sj⁆ = ⊥ := by
      rw [eq_bot_iff, Subgroup.commutator_le]; rintro _ ⟨m₀, rfl⟩ _ ⟨mj, rfl⟩
      rw [Subgroup.mem_bot]; ext r
      change ⁅Pi.mulSingle (M := fun _ : Fin k ↦ L) j₀ (m₀ : L) r,
        Pi.mulSingle (M := fun _ : Fin k ↦ L) j (mj : L) r⁆ = 1
      by_cases hr : r = j₀
      · subst hr; rw [Pi.mulSingle_eq_of_ne hj.symm, commutatorElement_one_right]
      · rw [Pi.mulSingle_eq_of_ne hr, commutatorElement_one_left]
    have hcomm_soc : ⁅Subgroup.socle (crownBasedPower L k ⧸ K),
        Subgroup.socle (crownBasedPower L k ⧸ K)⁆ = ⊥ := le_bot_iff.mp <|
      (Subgroup.commutator_mono (IsMonolithicNonabelianSocle.le_of_normal_of_ne_bot hN₀_ne)
        (IsMonolithicNonabelianSocle.le_of_normal_of_ne_bot hNj_ne)).trans
        (by rw [← Subgroup.map_commutator, hcomm_S, Subgroup.map_bot])
    exact hQ.not_isMulCommutative_socle (Subgroup.le_centralizer_iff_isMulCommutative.mp
      (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hcomm_soc))
  have hker_le : (crownBasedPowerProj L k j₀).ker ≤ K := fun x hx ↦
    mem_of_forall_range_crownSocleSingle_le
      (fun j ↦ (QuotientGroup.eq_one_iff _).mp
        ((x.2 j j₀).trans (by simp [show x.1 j₀ = 1 from hx])))
      (fun j hxj ↦ hall_other j (fun hjj ↦ hxj (hjj ▸ hx)))
  have hcard_eq : Nat.card ((crownBasedPowerProj L k j₀).ker : Subgroup (crownBasedPower L k)) =
      Nat.card K := by
    have h1 := Subgroup.card_mul_index (crownBasedPowerProj L k j₀).ker
    have h2 := Subgroup.card_mul_index K
    have hidx1 : (crownBasedPowerProj L k j₀).ker.index = Nat.card L := by
      rw [Subgroup.index_ker]
      exact Nat.card_congr (Equiv.ofBijective Subtype.val ⟨Subtype.val_injective,
        fun y ↦ let ⟨x, hx⟩ := crownBasedPowerProj_surjective L k j₀ y
          ⟨⟨_, Set.mem_range_self x⟩, hx⟩⟩)
    rw [hidx1] at h1; rw [Subgroup.index_eq_card K, Nat.card_congr e.toEquiv] at h2
    exact Nat.mul_right_cancel Nat.card_pos (h1.trans h2.symm)
  exact (Subgroup.eq_of_le_of_card_ge hker_le hcard_eq.ge).symm

/-- **Dalla Volta–Lucchini Generation Criterion**: for a finite monolithic group `L` with
non-abelian socle, a `t`-tuple `crownBasedPowerMk L (a i) (m i)` generates `crownBasedPower L η`
if and only if every coordinate column generates `L` and no two distinct columns are intertwined
by an automorphism in `autCentralizingQuotientSocle L`. -/
theorem closure_crownBasedPowerMk_eq_top_iff {t η : ℕ} (a : Fin t → L)
    (m : Fin t → Fin η → Subgroup.socle L) :
    Subgroup.closure (Set.range fun i : Fin t ↦ crownBasedPowerMk L (a i) (m i)) = ⊤ ↔
      (∀ j : Fin η, Subgroup.closure (Set.range fun i : Fin t ↦ a i * (m i j : L)) = ⊤) ∧
      ∀ j₁ j₂ : Fin η, j₁ ≠ j₂ → ∀ γ : autCentralizingQuotientSocle L,
        ∃ i : Fin t, γ.1 (a i * (m i j₁ : L)) ≠ a i * (m i j₂ : L) := by
  refine ⟨fun hH ↦ ⟨fun j ↦ ?_, fun j₁ j₂ hne γ ↦ ?_⟩, ?_⟩
  · have hmap := congr_arg (Subgroup.map (crownBasedPowerProj L η j)) hH
    rwa [Subgroup.map_top_of_surjective _ (crownBasedPowerProj_surjective L η j),
      MonoidHom.map_closure, ← Set.range_comp] at hmap
  · by_contra! hall
    let E : Subgroup (crownBasedPower L η) :=
      { carrier := {x | γ.1 (x.1 j₁) = x.1 j₂}, one_mem' := map_one γ.1
        mul_mem' {x y} hx hy := by
          change γ.1 (x.1 j₁ * y.1 j₁) = x.1 j₂ * y.1 j₂; rw [map_mul, hx, hy]
        inv_mem' {x} hx := by change γ.1 (x.1 j₁)⁻¹ = (x.1 j₂)⁻¹; rw [map_inv, hx] }
    have hHE : Subgroup.closure (Set.range fun i : Fin t ↦ crownBasedPowerMk L (a i) (m i)) ≤ E :=
      (Subgroup.closure_le _).mpr <| by rintro _ ⟨i, rfl⟩; exact hall i
    rw [hH] at hHE
    obtain ⟨n, hn, hn1⟩ := (Subgroup.socle L).bot_or_exists_ne_one.resolve_left
      (IsMonolithicNonabelianSocle.isMinimalNormal_socle (L := L)).ne_bot
    have hmem : crownSocleSingle L j₂ ⟨n, hn⟩ ∈ E := hHE (Subgroup.mem_top _)
    change γ.1 (Pi.mulSingle (M := fun _ : Fin η ↦ L) j₂ n j₁) =
      Pi.mulSingle (M := fun _ : Fin η ↦ L) j₂ n j₂ at hmem
    rw [Pi.mulSingle_eq_of_ne hne, map_one, Pi.mulSingle_eq_same] at hmem; exact hn1 hmem.symm
  · revert m; induction η with
    | zero =>
      intro _ _; have : Subsingleton (crownBasedPower L 0) :=
        ⟨fun x y ↦ Subtype.ext (funext fun j ↦ Fin.elim0 j)⟩
      exact Subsingleton.elim _ _
    | succ k ih =>
      intro m ⟨hcol, horb⟩; rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · let p₀ := crownBasedPowerProj L 1 0
        have hp₀_inj : Function.Injective p₀ := fun x y hxy ↦
          Subtype.ext <| funext fun j ↦ by rw [Fin.eq_zero j]; exact hxy
        have hmap : (Subgroup.closure
            (Set.range fun i : Fin t ↦ crownBasedPowerMk L (a i) (m i))).map p₀ = ⊤ := by
          rw [MonoidHom.map_closure, ← Set.range_comp]; exact hcol 0
        refine top_unique fun x _ ↦ ?_
        obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp (hmap ▸ Subgroup.mem_top (p₀ x))
        exact hp₀_inj hyx ▸ hy
      · let π := crownBasedPowerRestrict L (Nat.le_succ k)
        have hH' := ih (fun i j ↦ m i (Fin.castSucc j)) ⟨fun j ↦ hcol (Fin.castSucc j),
          fun j₁ j₂ hne γ ↦ horb (Fin.castSucc j₁) (Fin.castSucc j₂)
            ((Fin.castSucc_injective k).ne hne) γ⟩
        let H := Subgroup.closure (Set.range fun i : Fin t ↦ crownBasedPowerMk L (a i) (m i))
        have hmap_π : H.map π = ⊤ := by rw [← hH', MonoidHom.map_closure, ← Set.range_comp]; rfl
        let plast := crownBasedPowerProj L (k + 1) (Fin.last k)
        have hmap_last : H.map plast = ⊤ := by
          rw [MonoidHom.map_closure, ← Set.range_comp]; exact hcol (Fin.last k)
        let φ : crownBasedPower L (k + 1) →* crownBasedPower L k × L := π.prod plast
        have hφ_inj : Function.Injective φ := fun x y hxy ↦ Subtype.ext <| funext fun j ↦ by
          obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
          exact Fin.lastCases (motive := fun j ↦ x.1 j = y.1 j) h2
            (fun j' ↦ congr_fun (congr_arg Subtype.val h1) j') j
        let I : Subgroup (crownBasedPower L k × L) := H.map φ
        have hI₁ : Function.Surjective (Prod.fst ∘ I.subtype) := fun x ↦ by
          obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp (hmap_π ▸ Subgroup.mem_top x)
          exact ⟨⟨(π h, plast h), Subgroup.mem_map_of_mem φ hh⟩, rfl⟩
        have hI₂ : Function.Surjective (Prod.snd ∘ I.subtype) := fun y ↦ by
          obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp (hmap_last ▸ Subgroup.mem_top y)
          exact ⟨⟨(π h, plast h), Subgroup.mem_map_of_mem φ hh⟩, rfl⟩
        have hSnd_norm : I.goursatSnd.Normal := Subgroup.normal_goursatSnd hI₂
        have hSnd_le : I.goursatSnd ≤ Subgroup.socle L := fun l hl ↦ by
          obtain ⟨h, _, hEq⟩ := Subgroup.mem_map.mp (Subgroup.mem_goursatSnd.mp hl)
          obtain ⟨hπ1, hlast⟩ := Prod.mk.inj hEq; let j₀ : Fin k := ⟨0, hkpos⟩
          have hj₀ : h.1 (Fin.castSucc j₀) = 1 := congr_fun (congr_arg Subtype.val hπ1) j₀
          have hlast' : h.1 (Fin.last k) = l := hlast
          have hmk := h.2 (Fin.last k) (Fin.castSucc j₀); rw [hj₀, hlast'] at hmk
          exact (QuotientGroup.eq_one_iff l).mp (hmk.trans (QuotientGroup.mk_one _))
        rcases (IsMonolithicNonabelianSocle.isMinimalNormal_socle (L := L)).eq_bot_or_eq_self
            hSnd_norm hSnd_le with hbot | hself
        · exfalso; have := Subgroup.normal_goursatFst hI₁
          let eG := Subgroup.goursatMulEquiv hI₁ hI₂
          let eBot : L ⧸ I.goursatSnd ≃* L :=
            (QuotientGroup.quotientMulEquivOfEq hbot).trans (QuotientGroup.quotientBot (G := L))
          let eL : crownBasedPower L k ⧸ I.goursatFst ≃* L := eG.trans eBot
          obtain ⟨j₀, hj₀⟩ := exists_eq_ker_crownBasedPowerProj_of_quotient_mulEquiv I.goursatFst eL
          let eProj : crownBasedPower L k ⧸ I.goursatFst ≃* L :=
            QuotientGroup.liftEquiv I.goursatFst (crownBasedPowerProj_surjective L k j₀) hj₀
          let γ : MulAut L := eProj.symm.trans eL
          have hγ_apply : ∀ h ∈ H, γ (h.1 (Fin.castSucc j₀)) = h.1 (Fin.last k) := fun h hh ↦ by
            have heG := Subgroup.goursatMulEquiv_mk_of_mem hI₁ hI₂ (Subgroup.mem_map_of_mem φ hh)
            have h1 : eProj (QuotientGroup.mk (π h)) = h.1 (Fin.castSucc j₀) := rfl
            calc γ (h.1 (Fin.castSucc j₀))
                = eL (eProj.symm (eProj (QuotientGroup.mk (π h)))) := by rw [h1]; rfl
              _ = eBot (eG (QuotientGroup.mk (π h))) := by rw [eProj.symm_apply_apply]; rfl
              _ = h.1 (Fin.last k) := by rw [heG]; rfl
          have hγ_mem : γ ∈ autCentralizingQuotientSocle L := fun l ↦ by
            have hmap_j₀ : H.map (crownBasedPowerProj L (k + 1) (Fin.castSucc j₀)) = ⊤ := by
              rw [MonoidHom.map_closure, ← Set.range_comp]; exact hcol (Fin.castSucc j₀)
            obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.mp (hmap_j₀ ▸ Subgroup.mem_top l)
            change (h.1 (Fin.castSucc j₀))⁻¹ * γ (h.1 (Fin.castSucc j₀)) ∈ Subgroup.socle L
            rw [hγ_apply h hh]; exact QuotientGroup.eq.mp (h.2 (Fin.castSucc j₀) (Fin.last k))
          obtain ⟨i, hi⟩ := horb (Fin.castSucc j₀) (Fin.last k) (Fin.castSucc_ne_last j₀)
            ⟨γ, hγ_mem⟩
          exact hi (hγ_apply (crownBasedPowerMk L (a i) (m i))
            (Subgroup.subset_closure (Set.mem_range_self i)))
        · refine top_unique fun y _ ↦ ?_
          obtain ⟨h, hh, hπy⟩ := Subgroup.mem_map.mp (hmap_π ▸ Subgroup.mem_top (π y))
          have hker_π : π (h⁻¹ * y) = 1 := by simp [map_mul, hπy]
          let z := h⁻¹ * y
          have hz_soc : z.1 (Fin.last k) ∈ Subgroup.socle L := by
            let j₀ : Fin k := ⟨0, hkpos⟩
            have hj₀ : z.1 (Fin.castSucc j₀) = 1 := congr_fun (congr_arg Subtype.val hker_π) j₀
            have hmk := z.2 (Fin.last k) (Fin.castSucc j₀); rw [hj₀] at hmk
            exact (QuotientGroup.eq_one_iff _).mp (hmk.trans (QuotientGroup.mk_one _))
          obtain ⟨w, hwH, hwEq⟩ :=
            Subgroup.mem_map.mp (Subgroup.mem_goursatSnd.mp (hself ▸ hz_soc))
          have hzH : z ∈ H := (hφ_inj (hwEq.trans (Prod.ext hker_π.symm rfl)) : w = z) ▸ hwH
          exact (mul_inv_cancel_left h y : h * z = y) ▸ mul_mem hh hzH

omit [IsMonolithicNonabelianSocle L] in
private lemma exists_crownBasedPowerMk_closure_eq_top_of_isDGenerated {t k : ℕ}
    {a : Fin t → L} (ha : Subgroup.closure (Set.range a) = ⊤)
    (hgen : IsDGenerated (crownBasedPower L k) t) :
    ∃ m : Fin t → Fin k → Subgroup.socle L,
      Subgroup.closure (Set.range fun i : Fin t ↦ crownBasedPowerMk L (a i) (m i)) = ⊤ := by
  let g : Fin t → crownBasedPower L k := fun i ↦ crownBasedPowerMk L (a i) 1
  have hg_sup : Subgroup.closure (∅ ∪ Set.range g) ⊔ crownBasedPowerSocle L k = ⊤ := by
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have : Subsingleton (crownBasedPower L 0) :=
        ⟨fun x y ↦ Subtype.ext (funext fun j ↦ Fin.elim0 j)⟩
      exact Subsingleton.elim _ _
    · refine top_unique fun x _ ↦ ?_; let j₀ : Fin k := ⟨0, hkpos⟩
      have hmap : (Subgroup.closure (Set.range g)).map (crownBasedPowerProj L k j₀) = ⊤ := by
        rw [MonoidHom.map_closure, ← Set.range_comp]; simpa [g, Function.comp_def] using ha
      obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp (hmap ▸ Subgroup.mem_top (x.1 j₀))
      have hz : y⁻¹ * x ∈ crownBasedPowerSocle L k := fun j ↦ by
        have hyx' : y.1 j₀ = x.1 j₀ := hyx
        have h0 : (y⁻¹ * x).1 j₀ = 1 := by change (y.1 j₀)⁻¹ * x.1 j₀ = 1; rw [hyx', inv_mul_cancel]
        exact (QuotientGroup.eq_one_iff _).mp (((y⁻¹ * x).2 j j₀).trans (by simp [h0]))
      simpa only [Set.empty_union, mul_inv_cancel_left] using Subgroup.mul_mem_sup hy hz
  have : Group.FG (crownBasedPower L k) := Group.fg_iff_monoid_fg.mpr Monoid.fg_of_finite
  have hrel : minRelGenerators (crownBasedPower L k) (∅ : Set (crownBasedPower L k)) ≤ t :=
    minRelGenerators_empty_eq_rank (crownBasedPower L k) ▸ isDGenerated_iff_rank_le.mp hgen
  obtain ⟨n, hn⟩ := exists_lift_generators_of_minRelGenerators_le
    (crownBasedPowerSocle L k) (∅ : Set (crownBasedPower L k)) hrel hg_sup
  refine ⟨fun i j ↦ crownBasedPowerSocleMulEquiv L k (n i) j, ?_⟩
  have heq : (Set.range fun i : Fin t ↦
      crownBasedPowerMk L (a i) (fun j ↦ crownBasedPowerSocleMulEquiv L k (n i) j)) =
      (Set.range fun i : Fin t ↦ g i * (n i : crownBasedPower L k)) := by
    ext x; simp only [Set.mem_range]; refine exists_congr fun i ↦ ?_
    rw [show crownBasedPowerMk L (a i) (fun j ↦ crownBasedPowerSocleMulEquiv L k (n i) j) =
      g i * (n i : crownBasedPower L k) by ext j; simp [g]]
  rw [Set.empty_union] at hn; rwa [heq]

omit [Finite L] [IsMonolithicNonabelianSocle L] in
private lemma orbitRel_crownGenTuples_iff {t : ℕ} {a : Fin t → L}
    (n₁ n₂ : crownGenTuples L a) :
    MulAction.orbitRel (autCentralizingQuotientSocle L) (crownGenTuples L a) n₁ n₂ ↔
      ∃ γ : autCentralizingQuotientSocle L,
        ∀ i : Fin t, γ.1 (a i * (n₁.1 i : L)) = a i * (n₂.1 i : L) := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ⁻¹, fun i ↦ ?_⟩, fun ⟨γ, hγ⟩ ↦ ⟨γ⁻¹, ?_⟩⟩
  · rw [← crownGenTuples_mul_smul_coe γ⁻¹ n₁ i, ← hγ, inv_smul_smul]
  · apply Subtype.ext; funext i; apply Subtype.ext; apply mul_left_cancel (a := a i)
    rw [crownGenTuples_mul_smul_coe]
    exact (congr_arg γ.1.symm (hγ i)).symm.trans (γ.1.symm_apply_apply _)

private lemma isDGenerated_crownBasedPower_iff_le_card_orbits {t k : ℕ} {a : Fin t → L}
    (ha : Subgroup.closure (Set.range a) = ⊤) :
    IsDGenerated (crownBasedPower L k) t ↔
      k ≤ Nat.card (Quotient (MulAction.orbitRel (autCentralizingQuotientSocle L)
        (crownGenTuples L a))) := by
  let Orb := Quotient (MulAction.orbitRel (autCentralizingQuotientSocle L) (crownGenTuples L a))
  have : Finite (crownGenTuples L a) := Subtype.finite; have : Finite Orb := Quotient.finite _
  refine ⟨fun hgen ↦ ?_, fun hle ↦ ?_⟩
  · obtain ⟨m, hm⟩ := exists_crownBasedPowerMk_closure_eq_top_of_isDGenerated ha hgen
    obtain ⟨hcol, horb⟩ := (closure_crownBasedPowerMk_eq_top_iff a m).mp hm
    let f : Fin k → Orb := fun j ↦ Quotient.mk'' ⟨fun i ↦ m i j, hcol j⟩
    have hf_inj : Function.Injective f := fun j₁ j₂ hfj ↦ by
      by_contra hne; obtain ⟨γ, hγ⟩ := (orbitRel_crownGenTuples_iff _ _).mp (Quotient.exact' hfj)
      obtain ⟨i, hi⟩ := horb j₁ j₂ hne γ; exact hi (hγ i)
    simpa using Nat.card_le_card_of_injective f hf_inj
  · let eOrb : Fin (Nat.card Orb) ≃ Orb := (Finite.equivFin Orb).symm
    let rep : Fin k → crownGenTuples L a := fun j ↦ (eOrb (Fin.castLE hle j)).out
    let m : Fin t → Fin k → Subgroup.socle L := fun i j ↦ (rep j).1 i
    refine isDGenerated_iff_exists_fin_range.mpr ⟨_,
      (closure_crownBasedPowerMk_eq_top_iff a m).mpr ⟨fun j ↦ (rep j).2, fun j₁ j₂ hne γ ↦ ?_⟩⟩
    by_contra! hall
    have heq_q : (Quotient.mk'' (rep j₁) : Orb) = Quotient.mk'' (rep j₂) :=
      Quotient.sound' ((orbitRel_crownGenTuples_iff _ _).mpr ⟨γ, hall⟩)
    rw [Quotient.out_eq', Quotient.out_eq'] at heq_q
    exact hne (Fin.castLE_injective hle (eOrb.injective heq_q))

/-- For finite monolithic `L` with non-abelian socle and `a : Fin t → L` generating `L`,
`crownBasedPowerMaxRank L t` equals the number of `autCentralizingQuotientSocle L`-orbits on
`crownGenTuples L a`. -/
theorem crownBasedPowerMaxRank_eq_card_orbits {t : ℕ} {a : Fin t → L}
    (ha : Subgroup.closure (Set.range a) = ⊤) :
    crownBasedPowerMaxRank L t =
      Nat.card (Quotient (MulAction.orbitRel (autCentralizingQuotientSocle L)
        (crownGenTuples L a))) := by
  rw [crownBasedPowerMaxRank_def, show {k : ℕ | IsDGenerated (crownBasedPower L k) t} =
    Set.Iic _ from Set.ext fun _ ↦ isDGenerated_crownBasedPower_iff_le_card_orbits ha]
  exact csSup_Iic

/-- For finite monolithic `L` with non-abelian socle, `crownBasedPower L k` is `t`-generated if and
only if `k ≤ crownBasedPowerMaxRank L t`. -/
theorem isDGenerated_crownBasedPower_iff_le_maxRank {t k : ℕ} :
    IsDGenerated (crownBasedPower L k) t ↔ k ≤ crownBasedPowerMaxRank L t := by
  by_cases hLgen : IsDGenerated L t
  · obtain ⟨a, ha⟩ := isDGenerated_iff_exists_fin_range.mp hLgen
    rw [crownBasedPowerMaxRank_eq_card_orbits ha]
    exact isDGenerated_crownBasedPower_iff_le_card_orbits ha
  · have hset : {r : ℕ | IsDGenerated (crownBasedPower L r) t} = {0} := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      refine ⟨fun hr ↦ ?_, fun h0 ↦ ?_⟩
      · by_contra hne; exact hLgen (hr.of_surjective _
          (crownBasedPowerProj_surjective L r ⟨0, Nat.pos_of_ne_zero hne⟩))
      · subst h0; have : Subsingleton (crownBasedPower L 0) :=
          ⟨fun x y ↦ Subtype.ext (funext fun j ↦ Fin.elim0 j)⟩
        exact ⟨∅, by simp, Subsingleton.elim _ _⟩
    rw [crownBasedPowerMaxRank_def, hset, csSup_singleton, Nat.le_zero]; exact Set.ext_iff.mp hset k

/-- If `G` is `t`-generated and surjects onto `crownBasedPower L k`, then
`k ≤ crownBasedPowerMaxRank L t`. -/
theorem le_crownBasedPowerMaxRank_of_surjective {G : Type*} [Group G] {t k : ℕ}
    (hG : IsDGenerated G t) (f : G →* crownBasedPower L k) (hf : Function.Surjective f) :
    k ≤ crownBasedPowerMaxRank L t :=
  isDGenerated_crownBasedPower_iff_le_maxRank.mp (hG.of_surjective f hf)

/-- At maximum rank `δ = crownBasedPowerMaxRank L t`, `crownBasedPowerMk L (a i) (m i)` generates
`crownBasedPower L δ` iff every column lies in `crownGenTuples L a` and the induced map into
`X`-orbits is bijective. -/
theorem closure_crownBasedPowerMk_maxRank_eq_top_iff {t : ℕ} {a : Fin t → L}
    (ha : Subgroup.closure (Set.range a) = ⊤)
    (m : Fin t → Fin (crownBasedPowerMaxRank L t) → Subgroup.socle L) :
    Subgroup.closure (Set.range fun i : Fin t ↦ crownBasedPowerMk L (a i) (m i)) = ⊤ ↔
      ∃ hcol : ∀ j : Fin (crownBasedPowerMaxRank L t),
          Subgroup.closure (Set.range fun i : Fin t ↦ a i * (m i j : L)) = ⊤,
        Function.Bijective (fun j : Fin (crownBasedPowerMaxRank L t) ↦
          (Quotient.mk'' ⟨fun i ↦ m i j, hcol j⟩ :
            Quotient (MulAction.orbitRel (autCentralizingQuotientSocle L)
              (crownGenTuples L a)))) := by
  let Orb := Quotient (MulAction.orbitRel (autCentralizingQuotientSocle L) (crownGenTuples L a))
  have : Finite (crownGenTuples L a) := Subtype.finite; have : Finite Orb := Quotient.finite _
  rw [closure_crownBasedPowerMk_eq_top_iff a m]
  refine ⟨fun ⟨hcol, horb⟩ ↦ ⟨hcol, ?_⟩, fun ⟨hcol, hbij⟩ ↦ ⟨hcol, fun j₁ j₂ hne γ ↦ ?_⟩⟩
  · refine (Nat.bijective_iff_injective_and_card _).mpr ⟨fun j₁ j₂ hfj ↦ ?_,
      (Nat.card_fin _).trans (crownBasedPowerMaxRank_eq_card_orbits ha)⟩
    by_contra hne; obtain ⟨γ, hγ⟩ := (orbitRel_crownGenTuples_iff _ _).mp (Quotient.exact' hfj)
    obtain ⟨i, hi⟩ := horb j₁ j₂ hne γ; exact hi (hγ i)
  · by_contra! hall
    exact hne (hbij.1 (Quotient.sound' ((orbitRel_crownGenTuples_iff _ _).mpr ⟨γ, hall⟩)))

end DallaVoltaLucchini

section CrownWreath

/-- The wreath product $K = X \wr \mathrm{Sym}(\delta)$ of `autCentralizingQuotientSocle L` with
`Equiv.Perm (Fin δ)` acting on base coordinates via `(σ • f) j = f (σ⁻¹ j)`. -/
abbrev crownWreath (L : Type*) [Group L] (δ : ℕ) : Type _ :=
  SemidirectProduct (Fin δ → autCentralizingQuotientSocle L) (Equiv.Perm (Fin δ)) mulAutArrow

section WreathAPI
variable (L : Type*) [Group L]

/-- Coordinate permutation projection `crownWreath L δ →* Equiv.Perm (Fin δ)`. -/
def crownWreathProj (δ : ℕ) : crownWreath L δ →* Equiv.Perm (Fin δ) := SemidirectProduct.rightHom

@[simp, grind =] theorem crownWreathProj_apply {δ : ℕ} (w : crownWreath L δ) :
    crownWreathProj L δ w = w.right := rfl

/-- Single-coordinate embedding of `autCentralizingQuotientSocle L` into the base of
`crownWreath L δ`. -/
def crownWreathSingle {δ : ℕ} (j : Fin δ) :
    autCentralizingQuotientSocle L →* crownWreath L δ where
  toFun γ := SemidirectProduct.inl
    (Pi.mulSingle (M := fun _ : Fin δ ↦ autCentralizingQuotientSocle L) j γ)
  map_one' := by simp
  map_mul' _ _ := by simp [Pi.mulSingle_mul]

@[simp] theorem crownWreathSingle_left {δ : ℕ} (j : Fin δ) (γ : autCentralizingQuotientSocle L) :
    (crownWreathSingle L j γ).left = Pi.mulSingle j γ := rfl

@[simp] theorem crownWreathSingle_right {δ : ℕ} (j : Fin δ) (γ : autCentralizingQuotientSocle L) :
    (crownWreathSingle L j γ).right = 1 := rfl

/-- Multiplicative distributive action of `crownWreath L δ` on `crownBasedPower L δ` given by
`(w • x).1 j = (w.left j).1 (x.1 (w.right⁻¹ j))`. -/
instance instMulDistribMulActionCrownWreath (δ : ℕ) :
    MulDistribMulAction (crownWreath L δ) (crownBasedPower L δ) where
  smul w x := ⟨fun j ↦ (w.left j).1 (x.1 (w.right⁻¹ j)), fun i j ↦ by
    have hmod : ∀ (γ : autCentralizingQuotientSocle L) (l : L),
        QuotientGroup.mk (s := Subgroup.socle L) (γ.1 l) = QuotientGroup.mk l := fun γ l ↦
      (QuotientGroup.eq.mpr ((mem_autCentralizingQuotientSocle_iff L).mp γ.2 l)).symm
    rw [hmod (w.left i), hmod (w.left j)]; exact x.2 (w.right⁻¹ i) (w.right⁻¹ j)⟩
  one_smul _ := Subtype.ext <| funext fun _ ↦ rfl
  mul_smul w₁ w₂ x := Subtype.ext <| funext fun j ↦ by
    change ((w₁ * w₂).left j).1 (x.1 ((w₁ * w₂).right⁻¹ j)) =
      (w₁.left j).1 ((w₂.left (w₁.right⁻¹ j)).1 (x.1 (w₂.right⁻¹ (w₁.right⁻¹ j))))
    rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right, Pi.mul_apply,
      TauCeti.mulAutArrow_apply_apply_eq_apply_inv_smul]; rfl
  smul_mul w _ _ := Subtype.ext <| funext fun j ↦ map_mul (w.left j).1 _ _
  smul_one w := Subtype.ext <| funext fun j ↦ map_one (w.left j).1

@[simp, grind =] theorem crownWreath_smul_apply {δ : ℕ} (w : crownWreath L δ)
    (x : crownBasedPower L δ) (j : Fin δ) : (w • x).1 j = (w.left j).1 (x.1 (w.right⁻¹ j)) := rfl

/-- Normal base embedding `crownBasedPowerSocle L δ →* crownWreath L δ` sending a socle tuple to
coordinatewise inner conjugation, acting on `crownBasedPower L δ` by conjugation. -/
def crownSocleToWreath (δ : ℕ) : crownBasedPowerSocle L δ →* crownWreath L δ where
  toFun u := SemidirectProduct.inl
    (fun j ↦ ⟨MulAut.conj (u.1.1 j), conj_mem_autCentralizingQuotientSocle L (u.2 j)⟩)
  map_one' := by ext j <;> simp
  map_mul' u v := SemidirectProduct.ext (funext fun j ↦ Subtype.ext <|
    show MulAut.conj (u.1.1 j * v.1.1 j) = MulAut.conj (u.1.1 j) * MulAut.conj (v.1.1 j) from
      map_mul MulAut.conj _ _) (by simp)

@[simp] theorem crownSocleToWreath_smul {δ : ℕ} (u : crownBasedPowerSocle L δ)
    (x : crownBasedPower L δ) : crownSocleToWreath L δ u • x = u.1 * x * u.1⁻¹ := by
  ext j; simp [crownSocleToWreath, MulAut.conj_apply]

/-- The image of `Group.crownSocleToWreath L δ` is normal in `Group.crownWreath L δ`. -/
instance instNormalRangeCrownSocleToWreath (δ : ℕ) : (crownSocleToWreath L δ).range.Normal :=
  ⟨fun _ hx w ↦ by
    obtain ⟨u, rfl⟩ := hx
    refine ⟨⟨w • u.1, fun j ↦ Subgroup.characteristic_iff_le_comap.mp
      Subgroup.instCharacteristicSocle (w.left j).1 (u.2 (w.right⁻¹ j))⟩,
      SemidirectProduct.ext (funext fun j ↦ Subtype.ext ?_) (by simp [crownSocleToWreath])⟩
    simp only [crownSocleToWreath, MonoidHom.coe_mk, OneHom.coe_mk, SemidirectProduct.left_inl,
      SemidirectProduct.mul_left, SemidirectProduct.inv_left, SemidirectProduct.right_inl,
      SemidirectProduct.mul_right, mul_one, Pi.mul_apply, Pi.inv_apply,
      TauCeti.mulAutArrow_apply_apply_eq_apply_inv_smul, inv_inv]
    change MulAut.conj ((w.left j).1 (u.1.1 (w.right⁻¹ j))) =
      (w.left j).1 * MulAut.conj (u.1.1 (w.right⁻¹ j)) * ((w.left (w.right (w.right⁻¹ j))).1)⁻¹
    have hr : w.right (w.right⁻¹ j) = j := w.right.apply_symm_apply j
    rw [hr, MulAut.mul_conj_mul_inv]⟩

end WreathAPI

/-- **Wreath Transitivity at Maximum Rank**: for a finite monolithic group `L` with non-abelian
socle and `a : Fin t → L` generating `L`, `crownWreath L (crownBasedPowerMaxRank L t)` acts
transitively on generating `t`-tuples of the form `crownBasedPowerMk L (a i) (m i)`. -/
theorem exists_crownWreath_smul_eq_of_closure_eq_top {L : Type*} [Group L] [Finite L]
    [IsMonolithicNonabelianSocle L] {t : ℕ} {a : Fin t → L}
    (ha : Subgroup.closure (Set.range a) = ⊤)
    {μ m : Fin t → Fin (crownBasedPowerMaxRank L t) → Subgroup.socle L}
    (hμ : Subgroup.closure (Set.range fun i : Fin t ↦ crownBasedPowerMk L (a i) (μ i)) = ⊤)
    (hm : Subgroup.closure (Set.range fun i : Fin t ↦ crownBasedPowerMk L (a i) (m i)) = ⊤) :
    ∃ w : crownWreath L (crownBasedPowerMaxRank L t),
      ∀ i : Fin t, w • crownBasedPowerMk L (a i) (μ i) = crownBasedPowerMk L (a i) (m i) := by
  obtain ⟨_, hbij_μ⟩ := (closure_crownBasedPowerMk_maxRank_eq_top_iff ha μ).mp hμ
  obtain ⟨_, hbij_m⟩ := (closure_crownBasedPowerMk_maxRank_eq_top_iff ha m).mp hm
  let eμ := Equiv.ofBijective _ hbij_μ; let em := Equiv.ofBijective _ hbij_m
  let σ : Equiv.Perm (Fin (crownBasedPowerMaxRank L t)) := eμ.trans em.symm
  have horb : ∀ j : Fin (crownBasedPowerMaxRank L t),
      ∃ γ : autCentralizingQuotientSocle L,
        ∀ i : Fin t, γ.1 (a i * (μ i (σ⁻¹ j) : L)) = a i * (m i j : L) := fun j ↦
    (orbitRel_crownGenTuples_iff _ _).mp (Quotient.exact' (eμ.apply_symm_apply (em j)))
  choose f hf using horb; exact ⟨⟨f, σ⟩, fun i ↦ Subtype.ext (funext fun j ↦ hf j i)⟩

end CrownWreath
end Group

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- The alternating group `alternatingGroup (Fin 5)` is monolithic with non-abelian socle. -/
instance instIsMonolithicNonabelianSocleAlternatingGroupFinFive :
    Group.IsMonolithicNonabelianSocle (alternatingGroup (Fin 5)) := by
  have hS := Subgroup.isAlmostSimpleSocle_top_alternatingGroup_fin_five
  refine @Group.IsMonolithicNonabelianSocle.mk _ _
    ⟨ne_bot_of_le_ne_bot hS.isMinimalNormal.ne_bot
      (Group.le_monolith_iff.mpr fun _ _ hKne ↦ hS.le_of_normal_of_ne_bot hKne)⟩ ?_
  rw [Subgroup.socle_alternatingGroup_fin_five]
  exact fun _ ↦ Group.IsNonabelianSimple.not_isMulCommutative (G := alternatingGroup (Fin 5))
    Subgroup.topEquiv.surjective.isMulCommutative

/-- The symmetric group `Equiv.Perm (Fin 5)` is monolithic with non-abelian socle. -/
instance instIsMonolithicNonabelianSoclePermFinFive :
    Group.IsMonolithicNonabelianSocle (Equiv.Perm (Fin 5)) := by
  have hS := Subgroup.isAlmostSimpleSocle_alternatingGroup_fin_five
  refine @Group.IsMonolithicNonabelianSocle.mk _ _
    ⟨ne_bot_of_le_ne_bot hS.isMinimalNormal.ne_bot
      (Group.le_monolith_iff.mpr fun _ _ hKne ↦ hS.le_of_normal_of_ne_bot hKne)⟩ ?_
  rw [Subgroup.socle_perm_fin_five]
  exact Group.IsNonabelianSimple.not_isMulCommutative (G := alternatingGroup (Fin 5))

/-- `Group.crownBasedPower (Equiv.Perm (Fin 5)) 2` is a nontrivial finite group whose socle equals
`Group.crownBasedPowerSocle (Equiv.Perm (Fin 5)) 2`. -/
theorem Group.nontrivial_crownBasedPower_perm_fin_five :
    Nontrivial (Group.crownBasedPower (Equiv.Perm (Fin 5)) 2) ∧
      Subgroup.socle (Group.crownBasedPower (Equiv.Perm (Fin 5)) 2) =
        Group.crownBasedPowerSocle (Equiv.Perm (Fin 5)) 2 := by
  refine ⟨⟨1, ⟨fun _ ↦ Equiv.swap 0 1, fun _ _ ↦ rfl⟩, fun h ↦ ?_⟩,
    (Group.crownBasedPowerSocle_eq_socle 2).symm⟩
  exact absurd (congr_fun (congr_arg Subtype.val h) 0) (by decide)

/-- `Multiplicative (ZMod 4)` is monolithic, finite, and nontrivial, yet does **not** satisfy
`Group.IsMonolithicNonabelianSocle` because its socle is commutative. -/
theorem Group.not_isMonolithicNonabelianSocle_multiplicative_zmod_four :
    Group.IsMonolithic (Multiplicative (ZMod 4)) ∧
      ¬ Group.IsMonolithicNonabelianSocle (Multiplicative (ZMod 4)) :=
  ⟨Group.isMonolithic_multiplicative_zmod_four, fun h ↦ h.not_isMulCommutative_socle inferInstance⟩

end Witnesses
