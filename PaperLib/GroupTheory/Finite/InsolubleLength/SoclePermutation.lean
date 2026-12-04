module

public import PaperLib.GroupTheory.Automorphism.Outer
public import PaperLib.GroupTheory.FiniteSimpleGroup.Basic
public import PaperLib.GroupTheory.Solvable.DerivedLength
public import Mathlib.GroupTheory.Sylow
public import TauCeti.GroupTheory.Solvable

import PaperLib.GroupTheory.FiniteSimpleGroup.Classification.SemisimpleSocle
import PaperLib.GroupTheory.Finite.InsolubleLength.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Nilpotent

/-!
# Socle Factor-Permutation Action and Sylow $2$-Derived Length Reduction

For a finite group $G$ with trivial solvable radical $R(G) = \bot$ whose socle
$\mathrm{Soc}(G) \simeq^* \prod_{i : \mathrm{Fin}\,k} S_i$ decomposes as a finite direct product
of nonabelian simple groups $S_i$, conjugation on $\mathrm{Soc}(G)$ permutes the $k$ coordinate
factors and induces a canonical factor-permutation homomorphism
`PaperLib.Subgroup.socleFactorPermHom e : G →* Equiv.Perm (Fin k)`. This module establishes:

1. **Nonvanishing of derived subspaces in $\mathbb{F}_2$-permutation modules of $2$-groups**:
   if $g_0 \in R^{(d)}$ moves a point of a finite $R$-set $\Omega$ for a finite $2$-group $R$,
   then the $(d + 1)$-th iterated commutator-augmentation subspace of $\Omega \to \mathrm{ZMod}\,2$
   is nontrivial.
2. **Structure of the factor-permutation kernel $K = \ker(\mathrm{socleFactorPermHom}\,e)$**:
   $\mathrm{Soc}(G) \le K$, and when $G$ is finite with $R(G) = \bot$, the quotient
   $K / \mathrm{Soc}(G)$ embeds injectively into $\prod_{i : \mathrm{Fin}\,k} \mathrm{Out}(S_i)$.
3. **Sylow $2$-subgroup derived-length drop across $K$**: if every simple factor $S_i$ is finite of
   even order and every Sylow $2$-subgroup of $G$ has derived length at most $d + 1$, then every
   Sylow $2$-subgroup of $G / K$ has derived length at most $d$.

## Main definitions

- `PaperLib.Subgroup.socleFactorPermHom`: homomorphism `G →* Equiv.Perm (Fin k)` permuting the
  simple coordinate factors of `Subgroup.socle G` under conjugation.

## Main results

- `PaperLib.Subgroup.socle_le_ker_socleFactorPermHom`: `Subgroup.socle G` lies in the kernel of
  `PaperLib.Subgroup.socleFactorPermHom e`.
- `PaperLib.Subgroup.exists_injective_quotient_socle_ker_socleFactorPermHom`: injective embedding
  of `K / Subgroup.socle G` into `∀ i : Fin k, MulAut.OutAut (S i)` when
  `Subgroup.solvableRadical G` is trivial.
- `PaperLib.Subgroup.derivedLength_sylow_two_quotient_ker_socleFactorPermHom_le`: Sylow
  $2$-subgroup derived-length drop from $d + 1$ in $G$ to $d$ in
  `G ⧸ (PaperLib.Subgroup.socleFactorPermHom e).ker` when all simple factors $S_i$ have even
  cardinality.

## References

- E. I. Khukhro and P. Shumyatsky, *Nonsoluble and non-$p$-soluble length of finite groups*, Israel
  J. Math. 207 (2015), 507–525, `doi:10.1007/s11856-015-1180-x`.
- D. Gorenstein, R. Lyons, and R. Solomon, *The Classification of the Finite Simple Groups*,
  Mathematical Surveys and Monographs, vol. 40, no. 1, American Mathematical Society, 1994,
  `doi:10.1090/surv/040.1`.
- D. Gorenstein, *Finite Simple Groups*, Springer, 1982, `doi:10.1007/978-1-4684-8497-7`.
- D. Gorenstein, *Finite Groups*, American Mathematical Society, 2007, `ISBN 978-0-8218-4342-0`.
-/

public section

namespace PaperLib

/-! ### 1. Iterated Commutator Subspaces of $\mathbb{F}_2$-Permutation Modules -/

section F2PermModule

open scoped commutatorElement

private def permAct {R Ω : Type*} [Group R] [MulAction R Ω] (g : R) (v : Ω → ZMod 2) :
    Ω → ZMod 2 :=
  fun ω ↦ v (g⁻¹ • ω)

private lemma permAct_apply {R Ω : Type*} [Group R] [MulAction R Ω] (g : R) (v : Ω → ZMod 2)
    (ω : Ω) : permAct g v ω = v (g⁻¹ • ω) := rfl

private def permDerivedSubspace (R Ω : Type*) [Group R] [MulAction R Ω] :
    ℕ → AddSubgroup (Ω → ZMod 2)
  | 0 => ⊤
  | m + 1 => AddSubgroup.closure
      {u | ∃ g ∈ _root_.Subgroup.derivedSeries R m, ∃ v ∈ permDerivedSubspace R Ω m,
        u = permAct g v - v}

private lemma mem_permDerivedSubspace_succ {R Ω : Type*} [Group R] [MulAction R Ω] {m : ℕ}
    {g : R} (hg : g ∈ _root_.Subgroup.derivedSeries R m) {v : Ω → ZMod 2}
    (hv : v ∈ permDerivedSubspace R Ω m) :
    permAct g v - v ∈ permDerivedSubspace R Ω (m + 1) :=
  AddSubgroup.subset_closure ⟨g, hg, v, hv, rfl⟩

private lemma permDerivedSubspace_eq_of_surjective {R₁ R₂ Ω : Type*} [Group R₁] [Group R₂]
    [MulAction R₁ Ω] [MulAction R₂ Ω] (φ : R₁ →* R₂) (hφ : Function.Surjective φ)
    (hsmul : ∀ (r : R₁) (ω : Ω), φ r • ω = r • ω) (m : ℕ) :
    permDerivedSubspace R₁ Ω m = permDerivedSubspace R₂ Ω m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hact : ∀ (r : R₁) (v : Ω → ZMod 2), permAct (φ r) v = permAct r v := fun r v ↦ by
      ext ω
      simp only [permAct_apply, ← map_inv, hsmul]
    dsimp only [permDerivedSubspace]
    rw [ih]
    congr 1
    ext u
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨r, hr, v, hv, rfl⟩
      have hmem : φ r ∈ _root_.Subgroup.derivedSeries R₂ m :=
        _root_.Subgroup.map_derivedSeries_eq hφ m ▸ _root_.Subgroup.mem_map_of_mem φ hr
      exact ⟨φ r, hmem, v, hv, (hact r v).symm ▸ rfl⟩
    · rintro ⟨g, hg, v, hv, rfl⟩
      rw [← _root_.Subgroup.map_derivedSeries_eq hφ m] at hg
      obtain ⟨r, hr, rfl⟩ := _root_.Subgroup.mem_map.mp hg
      exact ⟨r, hr, v, hv, hact r v ▸ rfl⟩

private lemma map_permDerivedSubspace_le {R Ω₁ Ω₂ : Type*} [Group R] [MulAction R Ω₁]
    [MulAction R Ω₂] (L : (Ω₁ → ZMod 2) →+ (Ω₂ → ZMod 2))
    (hL : ∀ (g : R) (v : Ω₁ → ZMod 2), L (permAct g v) = permAct g (L v)) (m : ℕ) :
    (permDerivedSubspace R Ω₁ m).map L ≤ permDerivedSubspace R Ω₂ m := by
  induction m with
  | zero => exact le_top
  | succ m ih =>
    rw [AddSubgroup.map_le_iff_le_comap, permDerivedSubspace, AddSubgroup.closure_le]
    rintro _ ⟨g, hg, v, hv, rfl⟩
    rw [SetLike.mem_coe, AddSubgroup.mem_comap, map_sub, hL]
    exact mem_permDerivedSubspace_succ hg (ih (AddSubgroup.mem_map_of_mem L hv))

private lemma map_permDerivedSubspace_eq {R Ω₁ Ω₂ : Type*} [Group R] [MulAction R Ω₁]
    [MulAction R Ω₂] (L : (Ω₁ → ZMod 2) →+ (Ω₂ → ZMod 2)) (hsurj : Function.Surjective L)
    (hL : ∀ (g : R) (v : Ω₁ → ZMod 2), L (permAct g v) = permAct g (L v)) (m : ℕ) :
    (permDerivedSubspace R Ω₁ m).map L = permDerivedSubspace R Ω₂ m := by
  induction m with
  | zero => exact AddSubgroup.map_top_of_surjective L hsurj
  | succ m ih =>
    refine le_antisymm (map_permDerivedSubspace_le L hL (m + 1)) ?_
    dsimp only [permDerivedSubspace]
    rw [AddSubgroup.closure_le]
    rintro _ ⟨g, hg, w, hw, rfl⟩
    rw [← ih] at hw
    obtain ⟨v, hv, rfl⟩ := AddSubgroup.mem_map.mp hw
    refine ⟨permAct g v - v, mem_permDerivedSubspace_succ hg hv, ?_⟩
    rw [map_sub, hL]

@[ext]
private structure NormalElem {G : Type*} [Group G] (D : Subgroup G) where
  val : G
  prop : val ∈ D

private instance instMulActionNormalElem {G : Type*} [Group G] (D : Subgroup G) [hDn : D.Normal] :
    MulAction G (NormalElem D) where
  smul g x := ⟨g * x.val * g⁻¹, hDn.conj_mem x.val x.prop g⟩
  one_smul x := by ext; change 1 * x.val * 1⁻¹ = x.val; simp
  mul_smul g₁ g₂ x := by
    ext
    change (g₁ * g₂) * x.val * (g₁ * g₂)⁻¹ = g₁ * (g₂ * x.val * g₂⁻¹) * g₁⁻¹
    group

private lemma exists_central_involution_of_normal {G : Type*} [Group G] [Finite G]
    (hG : IsPGroup 2 G) {D : Subgroup G} [hDn : D.Normal] (hDne : D ≠ ⊥) :
    ∃ z : G, z ∈ D ∧ z ∈ _root_.Subgroup.center G ∧ z ≠ 1 ∧ z ^ 2 = 1 := by
  have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hDnt : Nontrivial ↥D := (_root_.Subgroup.nontrivial_iff_ne_bot D).mpr hDne
  let eD : NormalElem D ≃ ↥D :=
    { toFun := fun x ↦ ⟨x.val, x.prop⟩
      invFun := fun x ↦ ⟨x.1, x.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hfin : Finite (NormalElem D) := Finite.of_equiv ↥D eD.symm
  obtain ⟨n, hn_pos, hcardD⟩ := (hG.to_subgroup D).nontrivial_iff_card.mp hDnt
  have hdvd : 2 ∣ Nat.card (NormalElem D) := by
    rw [Nat.card_congr eD, hcardD]
    exact dvd_pow_self 2 hn_pos.ne'
  have hfix1 : (⟨1, D.one_mem⟩ : NormalElem D) ∈ MulAction.fixedPoints G (NormalElem D) :=
    fun g ↦ by change NormalElem.mk (g * 1 * g⁻¹) _ = _; simp
  obtain ⟨b, hb_fix, hb_ne⟩ :=
    hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point (NormalElem D) hdvd hfix1
  have hb1 : b.val ≠ 1 := fun h1 ↦ hb_ne (by cases b; subst h1; rfl)
  have hbZ : b.val ∈ _root_.Subgroup.center G := _root_.Subgroup.mem_center_iff.mpr fun g ↦
    eq_mul_of_mul_inv_eq (congrArg NormalElem.val (hb_fix g))
  obtain ⟨k, hk⟩ := hG.exists_orderOf_eq_pow b.val
  have hk_ne : k ≠ 0 := fun hk0 ↦ hb1 <| orderOf_eq_one_iff.mp (by rw [hk, hk0, pow_zero])
  let z : G := b.val ^ (2 ^ (k - 1))
  have hz2 : z ^ 2 = 1 := by
    dsimp only [z]
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk_ne),
      ← hk, pow_orderOf_eq_one]
  have hz1 : z ≠ 1 := fun hz ↦ by
    have hdvd_ord : orderOf b.val ∣ 2 ^ (k - 1) := orderOf_dvd_iff_pow_eq_one.mpr hz
    rw [hk] at hdvd_ord
    have hle : 2 ^ k ≤ 2 ^ (k - 1) := Nat.le_of_dvd (by positivity) hdvd_ord
    have hlt : 2 ^ (k - 1) < 2 ^ k :=
      Nat.pow_lt_pow_right (by decide) (Nat.sub_lt (Nat.pos_of_ne_zero hk_ne) zero_lt_one)
    omega
  exact ⟨z, D.pow_mem b.prop _, (_root_.Subgroup.center G).pow_mem hbZ _, hz1, hz2⟩

private def zSetoid {G Ω : Type*} [Group G] [MulAction G Ω] (ω₀ : Ω) (z : G) (hz2 : z ^ 2 = 1) :
    Setoid (MulAction.orbit G ω₀) where
  r x y := x = y ∨ x = z • y
  iseqv :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by
        rintro x y (rfl | rfl)
        · exact Or.inl rfl
        · refine Or.inr ?_; rw [smul_smul, ← sq, hz2, one_smul]
      trans := by
        rintro x y w (rfl | rfl) (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · left; rw [smul_smul, ← sq, hz2, one_smul] }

@[ext]
private structure ZOrbitQuot {G Ω : Type*} [Group G] [MulAction G Ω] (ω₀ : Ω) (z : G)
    (hzZ : z ∈ _root_.Subgroup.center G) (hz2 : z ^ 2 = 1) where
  quot : Quotient (zSetoid ω₀ z hz2)

private def zQuotMk {G Ω : Type*} [Group G] [MulAction G Ω] {ω₀ : Ω} {z : G}
    (hzZ : z ∈ _root_.Subgroup.center G) (hz2 : z ^ 2 = 1)
    (x : MulAction.orbit G ω₀) : ZOrbitQuot ω₀ z hzZ hz2 :=
  ⟨Quotient.mk (zSetoid ω₀ z hz2) x⟩

private def zOrbitQuotSmul {G Ω : Type*} [Group G] [MulAction G Ω] {ω₀ : Ω} {z : G}
    (hzZ : z ∈ _root_.Subgroup.center G) (hz2 : z ^ 2 = 1) (g : G)
    (b : ZOrbitQuot ω₀ z hzZ hz2) : ZOrbitQuot ω₀ z hzZ hz2 :=
  ⟨Quotient.map' (fun x ↦ g • x) (fun x y hxy ↦ by
    rcases hxy with rfl | rfl
    · exact Or.inl rfl
    · right; rw [smul_smul, _root_.Subgroup.mem_center_iff.mp hzZ g, ← smul_smul]) b.quot⟩

private instance instMulActionZOrbitQuot {G Ω : Type*} [Group G] [MulAction G Ω] {ω₀ : Ω} {z : G}
    (hzZ : z ∈ _root_.Subgroup.center G) (hz2 : z ^ 2 = 1) :
    MulAction G (ZOrbitQuot ω₀ z hzZ hz2) where
  smul := zOrbitQuotSmul hzZ hz2
  one_smul := fun ⟨b⟩ ↦ by
    refine ZOrbitQuot.ext ?_
    induction b using Quotient.ind with
    | _ x => exact congrArg (Quotient.mk (zSetoid ω₀ z hz2)) (one_smul G x)
  mul_smul a₁ a₂ := fun ⟨b⟩ ↦ by
    refine ZOrbitQuot.ext ?_
    induction b using Quotient.ind with
    | _ x => exact congrArg (Quotient.mk (zSetoid ω₀ z hz2)) (mul_smul a₁ a₂ x)

private instance instFiniteZOrbitQuot {G Ω : Type*} [Group G] [MulAction G Ω] [Finite Ω]
    {ω₀ : Ω} {z : G} (hzZ : z ∈ _root_.Subgroup.center G) (hz2 : z ^ 2 = 1) :
    Finite (ZOrbitQuot ω₀ z hzZ hz2) :=
  Finite.of_surjective (zQuotMk hzZ hz2) fun ⟨b⟩ ↦ by
    obtain ⟨x, rfl⟩ := Quotient.mk''_surjective b
    exact ⟨x, rfl⟩

private lemma zOrbit_smul_ne_self {G Ω : Type*} [Group G] [MulAction G Ω] {ω₀ : Ω} {z : G}
    (hzZ : z ∈ _root_.Subgroup.center G) (hzω₀ : z • ω₀ ≠ ω₀) (x : MulAction.orbit G ω₀) :
    z • x ≠ x := by
  obtain ⟨g, hg⟩ := x.2
  intro heq
  have hval : z • x.1 = x.1 := congrArg Subtype.val heq
  rw [← hg, smul_smul, ← _root_.Subgroup.mem_center_iff.mp hzZ g, ← smul_smul] at hval
  exact hzω₀ ((MulAction.injective g) hval)

private lemma permDerivedSubspace_ne_bot_same_univ.{u} :
    ∀ {d : ℕ} {R Ω : Type u} [Group R] [Finite R], IsPGroup 2 R → [Finite Ω] → [MulAction R Ω] →
      ∀ {g₀ : R}, g₀ ∈ _root_.Subgroup.derivedSeries R d → ∀ {i₀ : Ω}, g₀ • i₀ ≠ i₀ →
        permDerivedSubspace R Ω (d + 1) ≠ ⊥ := by
  classical
  intro d
  induction d with
  | zero =>
    intro R Ω _ _ _ _ _ g₀ hg₀ i₀ hi₀ hbot
    let v : Ω → ZMod 2 := fun ω ↦ if ω = i₀ then 1 else 0
    have hmem : permAct g₀ v - v ∈ permDerivedSubspace R Ω 1 :=
      mem_permDerivedSubspace_succ hg₀ (AddSubgroup.mem_top v)
    rw [hbot, AddSubgroup.mem_bot] at hmem
    have hval := congrFun hmem i₀
    have hne : g₀⁻¹ • i₀ ≠ i₀ := fun heq ↦ hi₀ (by simpa using (congrArg (g₀ • ·) heq).symm)
    simp [permAct_apply, v, hne] at hval
  | succ d ih =>
    intro R Ω _ _ hR _ _ g₀ hg₀ i₀ hi₀
    let ρ : R →* Equiv.Perm Ω := MulAction.toPermHom R Ω
    let G : Type u := ↥ρ.range
    let φ : R →* G := ρ.rangeRestrict
    have hφ_surj : Function.Surjective φ := ρ.rangeRestrict_surjective
    have hcompat : ∀ (r : R) (ω : Ω), φ r • ω = r • ω := fun _ _ ↦ rfl
    rw [permDerivedSubspace_eq_of_surjective φ hφ_surj hcompat (d + 2)]
    have hG : IsPGroup 2 G := hR.of_surjective φ hφ_surj
    let g₁ : G := φ g₀
    have hg₁ : g₁ ∈ _root_.Subgroup.derivedSeries G (d + 1) := by
      rw [← _root_.Subgroup.map_derivedSeries_eq hφ_surj (d + 1)]
      exact _root_.Subgroup.mem_map_of_mem φ hg₀
    have hi₁ : g₁ • i₀ ≠ i₀ := hi₀
    have hg₁_ne : g₁ ≠ 1 := fun h1 ↦ hi₁ (by rw [h1, one_smul])
    have hD_ne : _root_.Subgroup.derivedSeries G (d + 1) ≠ ⊥ := fun hbot ↦
      hg₁_ne (_root_.Subgroup.mem_bot.mp (hbot ▸ hg₁))
    have hD_norm : (_root_.Subgroup.derivedSeries G (d + 1)).Normal :=
      _root_.Subgroup.derivedSeries_normal G (d + 1)
    obtain ⟨z, hzD, hzZ, hz1, hz2⟩ := exists_central_involution_of_normal hG hD_ne
    have hex_ω₀ : ∃ ω₀ : Ω, z • ω₀ ≠ ω₀ := by
      by_contra hall
      push Not at hall
      exact hz1 (Subtype.ext (Equiv.ext hall))
    obtain ⟨ω₀, hzω₀⟩ := hex_ω₀
    let Δ := MulAction.orbit G ω₀
    let _ : Fintype Δ := Fintype.ofFinite Δ
    let extZero : (Δ → ZMod 2) →+ (Ω → ZMod 2) :=
      { toFun := fun f ω ↦ if h : ω ∈ MulAction.orbit G ω₀ then f ⟨ω, h⟩ else 0
        map_zero' := by ext ω; simp
        map_add' := fun f₁ f₂ ↦ by
          ext ω
          change (if h : ω ∈ MulAction.orbit G ω₀ then (f₁ + f₂) ⟨ω, h⟩ else 0) =
            (if h : ω ∈ MulAction.orbit G ω₀ then f₁ ⟨ω, h⟩ else 0) +
              (if h : ω ∈ MulAction.orbit G ω₀ then f₂ ⟨ω, h⟩ else 0)
          split_ifs <;> simp }
    have hext_inj : Function.Injective extZero := fun f₁ f₂ h12 ↦ by
      ext δ
      simpa [extZero, δ.2] using congrFun h12 δ.1
    have hext_eqv : ∀ (g : G) (f : Δ → ZMod 2), extZero (permAct g f) = permAct g (extZero f) :=
      fun g f ↦ by
        ext ω
        simp only [extZero, AddMonoidHom.coe_mk, ZeroHom.coe_mk, permAct_apply]
        by_cases h : ω ∈ MulAction.orbit G ω₀
        · have hgω : g⁻¹ • ω ∈ MulAction.orbit G ω₀ := by
            obtain ⟨k, rfl⟩ := h
            exact ⟨g⁻¹ * k, mul_smul g⁻¹ k ω₀⟩
          simp [h, hgω]; rfl
        · have hgω : g⁻¹ • ω ∉ MulAction.orbit G ω₀ := fun ⟨k, hk⟩ ↦
            h ⟨g * k, by change (g * k) • ω₀ = ω; rw [mul_smul, show k • ω₀ = g⁻¹ • ω from hk,
              smul_inv_smul]⟩
          simp [h, hgω]
    suffices hΔ_ne : permDerivedSubspace G Δ (d + 2) ≠ ⊥ by
      intro hΩ_bot
      apply hΔ_ne
      rw [eq_bot_iff]
      intro f hf
      have hmap : extZero f ∈ permDerivedSubspace G Ω (d + 2) :=
        map_permDerivedSubspace_le extZero hext_eqv (d + 2) (AddSubgroup.mem_map_of_mem _ hf)
      rw [hΩ_bot, AddSubgroup.mem_bot] at hmap
      exact AddSubgroup.mem_bot.mpr (hext_inj (hmap.trans extZero.map_zero.symm))
    let Δbar : Type u := ZOrbitQuot ω₀ z hzZ hz2
    let q : Δ → Δbar := zQuotMk hzZ hz2
    have hq_surj : Function.Surjective q := fun ⟨b⟩ ↦ by
      obtain ⟨x, rfl⟩ := Quotient.mk''_surjective b
      exact ⟨x, rfl⟩
    have hq_smul : ∀ (g : G) (δ : Δ), q (g • δ) = g • q δ := fun _ _ ↦ rfl
    have hq_eq_iff : ∀ δ₁ δ₂ : Δ, q δ₁ = q δ₂ ↔ δ₁ = δ₂ ∨ δ₁ = z • δ₂ := fun δ₁ δ₂ ↦
      ⟨fun h ↦ (Quotient.eq (r := zSetoid ω₀ z hz2)).mp (congrArg ZOrbitQuot.quot h),
        fun h ↦ congrArg ZOrbitQuot.mk (Quotient.sound h)⟩
    have hfiber : ∀ δ₀ : Δ,
        Finset.univ.filter (fun δ : Δ ↦ q δ = q δ₀) = ({δ₀, z • δ₀} : Finset Δ) := fun δ₀ ↦ by
      ext δ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      exact hq_eq_iff δ δ₀
    let blockSum : (Δ → ZMod 2) →+ (Δbar → ZMod 2) :=
      { toFun := fun f b ↦ ∑ δ ∈ Finset.univ.filter (fun δ : Δ ↦ q δ = b), f δ
        map_zero' := by ext b; simp
        map_add' := fun f₁ f₂ ↦ by ext b; simp [Finset.sum_add_distrib] }
    have hblock_apply : ∀ (f : Δ → ZMod 2) (δ₀ : Δ),
        blockSum f (q δ₀) = f δ₀ + f (z • δ₀) := fun f δ₀ ↦ by
      change ∑ δ ∈ Finset.univ.filter (fun δ : Δ ↦ q δ = q δ₀), f δ = f δ₀ + f (z • δ₀)
      rw [hfiber δ₀, Finset.sum_pair (zOrbit_smul_ne_self hzZ hzω₀ δ₀).symm]
    have hblock_eqv : ∀ (g : G) (f : Δ → ZMod 2),
        blockSum (permAct g f) = permAct g (blockSum f) := fun g f ↦ by
      ext b
      obtain ⟨δ₀, rfl⟩ := hq_surj b
      rw [permAct_apply, ← hq_smul, hblock_apply, hblock_apply]
      simp only [permAct_apply]
      have hcomm : g⁻¹ • (z • δ₀) = z • (g⁻¹ • δ₀) := by
        rw [smul_smul, _root_.Subgroup.mem_center_iff.mp hzZ g⁻¹, ← smul_smul]
      rw [hcomm]
    have hblock_surj : Function.Surjective blockSum := fun w ↦ by
      let sec : Δbar → Δ := Function.surjInv hq_surj
      have hsec : ∀ b : Δbar, q (sec b) = b := Function.surjInv_eq hq_surj
      let f : Δ → ZMod 2 := fun δ ↦ if δ = sec (q δ) then w (q δ) else 0
      refine ⟨f, ?_⟩
      ext b
      have hb_eq : blockSum f b = f (sec b) + f (z • sec b) := by
        simpa only [hsec b] using hblock_apply f (sec b)
      rw [hb_eq]
      have hne : z • sec b ≠ sec b := zOrbit_smul_ne_self hzZ hzω₀ (sec b)
      have hq_z : q (z • sec b) = b := (hq_eq_iff _ _).mpr (Or.inr rfl) |>.trans (hsec b)
      simp [f, hsec b, hq_z, hne]
    have hex_d : ∃ h ∈ _root_.Subgroup.derivedSeries G d, ∃ b : Δbar, h • b ≠ b := by
      by_contra hall
      push Not at hall
      have hact_pair : ∀ {h : G}, h ∈ _root_.Subgroup.derivedSeries G d → ∀ δ : Δ,
          h • δ = δ ∨ h • δ = z • δ := fun {h} hh δ ↦ by
        have hqb : q (h • δ) = q δ := by rw [hq_smul, hall h hh (q δ)]
        exact (hq_eq_iff _ _).mp hqb
      have hcomm_triv : ∀ {h₁ h₂ : G}, h₁ ∈ _root_.Subgroup.derivedSeries G d →
          h₂ ∈ _root_.Subgroup.derivedSeries G d → ∀ δ : Δ, ⁅h₁, h₂⁆ • δ = δ := by
        intro h₁ h₂ hh₁ hh₂ δ
        have hz_comm : ∀ g : G, ∀ x : Δ, g • (z • x) = z • (g • x) := fun g x ↦ by
          rw [smul_smul, _root_.Subgroup.mem_center_iff.mp hzZ g, ← smul_smul]
        have hz2_smul : ∀ x : Δ, z • (z • x) = x := fun x ↦ by
          rw [smul_smul, ← sq, hz2, one_smul]
        have hinv_act : ∀ {g : G} {x : Δ}, g • x = z • x → g⁻¹ • x = z • x := fun {g x} hgx ↦ by
          apply MulAction.injective g
          change g • (g⁻¹ • x) = g • (z • x)
          rw [smul_inv_smul, hz_comm, hgx, hz2_smul]
        have hinv_fix : ∀ {g : G} {x : Δ}, g • x = x → g⁻¹ • x = x := fun {g x} hgx ↦ by
          apply MulAction.injective g
          change g • (g⁻¹ • x) = g • x
          rw [smul_inv_smul, hgx]
        rw [commutatorElement_def, mul_smul, mul_smul, mul_smul]
        rcases hact_pair hh₂ δ with h2 | h2 <;> rcases hact_pair hh₁ δ with h1 | h1
        · rw [hinv_fix h2, hinv_fix h1, h2, h1]
        · rw [hinv_fix h2, hinv_act h1, hz_comm, h2, hz_comm, h1, hz2_smul]
        · rw [hinv_act h2, hz_comm, hinv_fix h1, hz_comm, h2, hz2_smul, h1]
        · rw [hinv_act h2, hz_comm, hinv_act h1, hz2_smul, h2, hz_comm, h1, hz2_smul]
      have hle_ker : _root_.Subgroup.derivedSeries G (d + 1) ≤ (MulAction.toPermHom G Δ).ker := by
        rw [_root_.Subgroup.derivedSeries_succ, _root_.Subgroup.commutator_le]
        intro h₁ hh₁ h₂ hh₂
        rw [MonoidHom.mem_ker]
        ext δ
        exact congrArg Subtype.val (hcomm_triv hh₁ hh₂ δ)
      have hz_ker : z ∈ (MulAction.toPermHom G Δ).ker := hle_ker hzD
      rw [MonoidHom.mem_ker] at hz_ker
      have hω₀_mem : ω₀ ∈ MulAction.orbit G ω₀ := MulAction.mem_orbit_self ω₀
      have hfix : z • (⟨ω₀, hω₀_mem⟩ : Δ) = ⟨ω₀, hω₀_mem⟩ := Equiv.congr_fun hz_ker ⟨ω₀, hω₀_mem⟩
      exact hzω₀ (congrArg Subtype.val hfix)
    obtain ⟨h, hhD, b, hb⟩ := hex_d
    have hbar_ne : permDerivedSubspace G Δbar (d + 1) ≠ ⊥ := ih hG hhD hb
    rw [← map_permDerivedSubspace_eq blockSum hblock_surj hblock_eqv (d + 1)] at hbar_ne
    have hex_v : ∃ v ∈ permDerivedSubspace G Δ (d + 1), blockSum v ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hbar_ne
      rw [eq_bot_iff]
      rintro _ ⟨v, hv, rfl⟩
      exact AddSubgroup.mem_bot.mpr (hall v hv)
    obtain ⟨v, hv, hv_ne⟩ := hex_v
    have hex_δ : ∃ δ₀ : Δ, blockSum v (q δ₀) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hv_ne
      ext b'
      obtain ⟨δ₀, rfl⟩ := hq_surj b'
      exact hall δ₀
    obtain ⟨δ₀, hδ₀⟩ := hex_δ
    rw [hblock_apply] at hδ₀
    intro hΔ_bot
    have hmem : permAct z v - v ∈ permDerivedSubspace G Δ (d + 2) :=
      mem_permDerivedSubspace_succ hzD hv
    rw [hΔ_bot, AddSubgroup.mem_bot] at hmem
    have hev := congrFun hmem (z • δ₀)
    have hzin : z⁻¹ • (z • δ₀) = δ₀ := inv_smul_smul z δ₀
    simp only [_root_.Pi.sub_apply, _root_.Pi.zero_apply, permAct_apply, hzin, sub_eq_zero] at hev
    rw [← hev] at hδ₀
    exact hδ₀ ((by decide : ∀ c : ZMod 2, c + c = 0) (v δ₀))

private lemma permDerivedSubspace_ne_bot.{u, v} {R : Type u} {Ω : Type v} [Group R]
    (hR : IsPGroup 2 R) [Finite Ω] [MulAction R Ω] {d : ℕ} {g₀ : R}
    (hg₀ : g₀ ∈ _root_.Subgroup.derivedSeries R d) {i₀ : Ω} (hi₀ : g₀ • i₀ ≠ i₀) :
    permDerivedSubspace R Ω (d + 1) ≠ ⊥ := by
  let ρ : R →* Equiv.Perm Ω := MulAction.toPermHom R Ω
  let G : Type v := ↥ρ.range
  let φ : R →* G := ρ.rangeRestrict
  have hφ_surj : Function.Surjective φ := ρ.rangeRestrict_surjective
  have hcompat : ∀ (r : R) (ω : Ω), φ r • ω = r • ω := fun _ _ ↦ rfl
  rw [permDerivedSubspace_eq_of_surjective φ hφ_surj hcompat (d + 1)]
  have hg₁ : φ g₀ ∈ _root_.Subgroup.derivedSeries G d :=
    _root_.Subgroup.map_derivedSeries_eq hφ_surj d ▸ _root_.Subgroup.mem_map_of_mem φ hg₀
  exact permDerivedSubspace_ne_bot_same_univ.{v} (hR.of_surjective φ hφ_surj) hg₁ hi₀

end F2PermModule

/-! ### 2. Socle Coordinate-Factor Permutations and Outer Automorphism Embedding -/

section SimpleProdAut

universe u

private def coordFactor {k : ℕ} (S : Fin k → Type u) [∀ i, Group (S i)] (i : Fin k) :
    Subgroup (∀ j, S j) :=
  (MonoidHom.mulSingle S i).range

private lemma coordFactor_normal {k : ℕ} (S : Fin k → Type u) [∀ i, Group (S i)] (i : Fin k) :
    (coordFactor S i).Normal := by
  classical
  refine ⟨?_⟩
  rintro _ ⟨s, rfl⟩ g
  refine ⟨g i * s * (g i)⁻¹, ?_⟩
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

private lemma mulSingle_injective {k : ℕ} (S : Fin k → Type u) [∀ i, Group (S i)] (i : Fin k) :
    Function.Injective (MonoidHom.mulSingle S i) := by
  classical
  intro s₁ s₂ h
  simpa using congrFun h i

private noncomputable def coordFactorEquiv {k : ℕ} (S : Fin k → Type u) [∀ i, Group (S i)]
    (i : Fin k) : S i ≃* ↥(coordFactor S i) :=
  _root_.MulEquiv.ofBijective (MonoidHom.mulSingle S i).rangeRestrict
    ⟨fun _ _ h ↦ mulSingle_injective S i (congrArg Subtype.val h),
      (MonoidHom.mulSingle S i).rangeRestrict_surjective⟩

private lemma coordFactor_eq_iff {k : ℕ} (S : Fin k → Type u) [∀ i, Group (S i)]
    [∀ i, Nontrivial (S i)] {i₁ i₂ : Fin k} :
    coordFactor S i₁ = coordFactor S i₂ ↔ i₁ = i₂ := by
  classical
  refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ rfl⟩
  obtain ⟨s, hs1⟩ := exists_ne (1 : S i₁)
  have hmem : MonoidHom.mulSingle S i₁ s ∈ coordFactor S i₂ := h ▸ ⟨s, rfl⟩
  obtain ⟨t, ht⟩ := hmem
  have hev := congrFun ht i₁
  have hne' : i₁ ≠ i₂ := hne
  simp [hne'] at hev
  exact hs1 hev.symm

private lemma exists_map_coordFactor_eq {k : ℕ} (S : Fin k → Type u) [∀ i, Group (S i)]
    [∀ i, _root_.Group.IsNonabelianSimple (S i)] (α : MulAut (∀ i, S i)) (i : Fin k) :
    ∃ j : Fin k, (coordFactor S i).map α.toMonoidHom = coordFactor S j := by
  classical
  let N : Subgroup (∀ r, S r) := (coordFactor S i).map α.toMonoidHom
  have hN_norm : N.Normal := α.normal_map_iff.mpr (coordFactor_normal S i)
  let eMap : ↥(coordFactor S i) ≃* ↥N :=
    (coordFactor S i).equivMapOfInjective α.toMonoidHom α.injective
  let eN : S i ≃* ↥N := (coordFactorEquiv S i).trans eMap
  have hN_simp : _root_.Group.IsNonabelianSimple ↥N :=
    _root_.Group.IsNonabelianSimple.of_mulEquiv eN
  obtain ⟨s, hs1⟩ := exists_ne (1 : S i)
  let f : ∀ r, S r := (eN s).1
  have hfN : f ∈ N := (eN s).2
  have hf_ne : f ≠ 1 := fun hf1 ↦
    hs1 ((map_eq_one_iff eN eN.injective).mp (Subtype.ext hf1))
  have hex_j : ∃ j : Fin k, f j ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hf_ne (funext hall)
  obtain ⟨j, hfj⟩ := hex_j
  have hle : coordFactor S j ≤ N := Pi.range_mulSingle_le_of_normal_of_apply_ne_one hfN hfj
  let K : Subgroup ↥N := (coordFactor S j).subgroupOf N
  have hCj_norm : (coordFactor S j).Normal := coordFactor_normal S j
  have hK_norm : K.Normal := _root_.Subgroup.normal_subgroupOf
  obtain ⟨t, ht1⟩ := exists_ne (1 : S j)
  have hK_ne : K ≠ ⊥ := fun hbot ↦ by
    have htC : MonoidHom.mulSingle S j t ∈ coordFactor S j := ⟨t, rfl⟩
    have htK : (⟨MonoidHom.mulSingle S j t, hle htC⟩ : ↥N) ∈ K := htC
    rw [hbot, _root_.Subgroup.mem_bot, Subtype.ext_iff] at htK
    exact ht1 (by simpa using congrFun htK j)
  have hK_top : K = ⊤ := (_root_.Subgroup.Normal.eq_bot_or_eq_top K).resolve_left hK_ne
  refine ⟨j, le_antisymm (fun x hx ↦ ?_) hle⟩
  have hxK : (⟨x, hx⟩ : ↥N) ∈ K := hK_top.symm ▸ _root_.Subgroup.mem_top _
  exact hxK

private noncomputable def autPermFun {k : ℕ} (S : Fin k → Type u) [∀ i, Group (S i)]
    [∀ i, _root_.Group.IsNonabelianSimple (S i)] (α : MulAut (∀ i, S i)) (i : Fin k) : Fin k :=
  Classical.choose (exists_map_coordFactor_eq S α i)

private lemma map_coordFactor_autPermFun {k : ℕ} (S : Fin k → Type u) [∀ i, Group (S i)]
    [∀ i, _root_.Group.IsNonabelianSimple (S i)] (α : MulAut (∀ i, S i)) (i : Fin k) :
    (coordFactor S i).map α.toMonoidHom = coordFactor S (autPermFun S α i) :=
  Classical.choose_spec (exists_map_coordFactor_eq S α i)

private lemma autPermFun_one {k : ℕ} (S : Fin k → Type u) [∀ i, Group (S i)]
    [∀ i, _root_.Group.IsNonabelianSimple (S i)] (i : Fin k) :
    autPermFun S 1 i = i := by
  apply (coordFactor_eq_iff S).mp
  rw [← map_coordFactor_autPermFun S 1 i]
  exact _root_.Subgroup.map_id (coordFactor S i)

private lemma autPermFun_mul {k : ℕ} (S : Fin k → Type u) [∀ i, Group (S i)]
    [∀ i, _root_.Group.IsNonabelianSimple (S i)] (α β : MulAut (∀ i, S i)) (i : Fin k) :
    autPermFun S (α * β) i = autPermFun S α (autPermFun S β i) := by
  apply (coordFactor_eq_iff S).mp
  rw [← map_coordFactor_autPermFun S (α * β) i, ← map_coordFactor_autPermFun S α,
    ← map_coordFactor_autPermFun S β i]
  have hcomp : (α * β).toMonoidHom = α.toMonoidHom.comp β.toMonoidHom := rfl
  rw [hcomp, ← _root_.Subgroup.map_map]

private noncomputable def autPermHom {k : ℕ} (S : Fin k → Type u) [∀ i, Group (S i)]
    [∀ i, _root_.Group.IsNonabelianSimple (S i)] :
    MulAut (∀ i, S i) →* Equiv.Perm (Fin k) where
  toFun α :=
    { toFun := autPermFun S α
      invFun := autPermFun S α⁻¹
      left_inv := fun i ↦ by rw [← autPermFun_mul, inv_mul_cancel, autPermFun_one]
      right_inv := fun i ↦ by rw [← autPermFun_mul, mul_inv_cancel, autPermFun_one] }
  map_one' := Equiv.ext (autPermFun_one S)
  map_mul' α β := Equiv.ext (autPermFun_mul S α β)

private lemma map_coordFactor_eq {k : ℕ} (S : Fin k → Type u) [∀ i, Group (S i)]
    [∀ i, _root_.Group.IsNonabelianSimple (S i)] (α : MulAut (∀ i, S i)) (i : Fin k) :
    (coordFactor S i).map α.toMonoidHom = coordFactor S (autPermHom S α i) :=
  map_coordFactor_autPermFun S α i

private lemma apply_mulSingle_of_mem_ker_autPermHom {k : ℕ} (S : Fin k → Type u)
    [∀ i, Group (S i)] [∀ i, _root_.Group.IsNonabelianSimple (S i)] {α : MulAut (∀ i, S i)}
    (hα : α ∈ (autPermHom S).ker) (i : Fin k) (s : S i) :
    α (MonoidHom.mulSingle S i s) =
      MonoidHom.mulSingle S i (α (MonoidHom.mulSingle S i s) i) := by
  classical
  have hmap : (coordFactor S i).map α.toMonoidHom = coordFactor S i := by
    rw [map_coordFactor_eq]
    have h1 : autPermHom S α = 1 := hα
    rw [h1, Equiv.Perm.one_apply]
  have hmem : α (MonoidHom.mulSingle S i s) ∈ coordFactor S i :=
    hmap ▸ _root_.Subgroup.mem_map_of_mem α.toMonoidHom ⟨s, rfl⟩
  obtain ⟨t, ht⟩ := hmem
  have hti : t = α (MonoidHom.mulSingle S i s) i := by simpa using congrFun ht i
  rw [← hti, ht]

private noncomputable def kerCoordAut {k : ℕ} (S : Fin k → Type u) [∀ i, Group (S i)]
    [∀ i, _root_.Group.IsNonabelianSimple (S i)] {α : MulAut (∀ i, S i)}
    (hα : α ∈ (autPermHom S).ker) (i : Fin k) : MulAut (S i) where
  toFun s := α (MonoidHom.mulSingle S i s) i
  invFun s := α⁻¹ (MonoidHom.mulSingle S i s) i
  left_inv s := by
    dsimp only
    rw [← apply_mulSingle_of_mem_ker_autPermHom S hα i s, MulAut.inv_apply_self]
    classical
    simp
  right_inv s := by
    dsimp only
    have hinv : α⁻¹ ∈ (autPermHom S).ker := (autPermHom S).ker.inv_mem hα
    rw [← apply_mulSingle_of_mem_ker_autPermHom S hinv i s, MulAut.apply_inv_self]
    classical
    simp
  map_mul' s₁ s₂ := by
    classical
    rw [map_mul (MonoidHom.mulSingle S i), map_mul α, _root_.Pi.mul_apply]

private lemma apply_eq_kerCoordAut {k : ℕ} (S : Fin k → Type u) [∀ i, Group (S i)]
    [∀ i, _root_.Group.IsNonabelianSimple (S i)] {α : MulAut (∀ i, S i)}
    (hα : α ∈ (autPermHom S).ker) (f : ∀ j, S j) (i : Fin k) :
    α f i = kerCoordAut S hα i (f i) := by
  classical
  let M_compl : Subgroup (∀ j, S j) := (_root_.Pi.evalMonoidHom S i).ker
  have hM_norm : M_compl.Normal := inferInstance
  let N_pre : Subgroup (∀ j, S j) := M_compl.comap α.toMonoidHom
  have hN_norm : N_pre.Normal := hM_norm.comap α.toMonoidHom
  let g : ∀ j, S j := Function.update f i 1
  have hg_mem : g ∈ N_pre := by
    rw [Pi.mem_normal_iff_forall_ne_one N_pre g]
    intro j hj_ne
    have hji : j ≠ i := fun hjeq ↦ hj_ne (by subst hjeq; simp [g])
    rintro _ ⟨t, rfl⟩
    change α (MonoidHom.mulSingle S j t) i = 1
    rw [apply_mulSingle_of_mem_ker_autPermHom S hα j t]
    simp [hji.symm]
  have hfg : f = MonoidHom.mulSingle S i (f i) * g := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [g]
    · simp [g, hj]
  have hαg : α g i = 1 := hg_mem
  conv_lhs => rw [hfg, map_mul α, _root_.Pi.mul_apply, hαg, mul_one]
  rfl

private noncomputable def kerToOutAutPi {k : ℕ} (S : Fin k → Type u) [∀ i, Group (S i)]
    [∀ i, _root_.Group.IsNonabelianSimple (S i)] :
    ↥(autPermHom S).ker →* (∀ i : Fin k, MulAut.OutAut (S i)) where
  toFun x i := MulAut.outAutMk (S i) (kerCoordAut S x.2 i)
  map_one' := by
    ext i
    have h1 : kerCoordAut S (autPermHom S).ker.one_mem i = 1 := by
      ext s; classical simp [kerCoordAut]
    rw [h1, map_one, _root_.Pi.one_apply]
  map_mul' x y := by
    ext i
    have hmul : kerCoordAut S ((autPermHom S).ker.mul_mem x.2 y.2) i =
        kerCoordAut S x.2 i * kerCoordAut S y.2 i := by
      ext s
      change (x.1 * y.1) (MonoidHom.mulSingle S i s) i =
        x.1 (MonoidHom.mulSingle S i (y.1 (MonoidHom.mulSingle S i s) i)) i
      rw [← apply_mulSingle_of_mem_ker_autPermHom S y.2 i s]
      rfl
    rw [hmul, map_mul, _root_.Pi.mul_apply]

private noncomputable def socleToAutPi {G : Type u} [Group G] {k : ℕ} {S : Fin k → Type u}
    [∀ i, Group (S i)] (e : _root_.Subgroup.socle G ≃* (∀ i, S i)) :
    G →* MulAut (∀ i, S i) :=
  (MulAut.congr e).toMonoidHom.comp (_root_.Subgroup.socleConjHom G)

private lemma socleToAutPi_injective {G : Type u} [Group G] [Finite G]
    (hR : _root_.Subgroup.solvableRadical G = ⊥) {k : ℕ} {S : Fin k → Type u} [∀ i, Group (S i)]
    (e : _root_.Subgroup.socle G ≃* (∀ i, S i)) :
    Function.Injective (socleToAutPi e) :=
  (MulAut.congr e).injective.comp
    (_root_.Subgroup.socleConjHom_injective_of_solvableRadical_eq_bot hR)

private lemma socleToAutPi_mem_socle {G : Type u} [Group G] {k : ℕ} {S : Fin k → Type u}
    [∀ i, Group (S i)] (e : _root_.Subgroup.socle G ≃* (∀ i, S i)) (m : _root_.Subgroup.socle G) :
    socleToAutPi e m.1 = MulAut.conj (e m) := by
  ext f i
  have hsub : _root_.Subgroup.socleConjHom G m.1 (e.symm f) = m * e.symm f * m⁻¹ := by
    ext; simp [_root_.Subgroup.socleConjHom_apply_coe]
  change e (_root_.Subgroup.socleConjHom G m.1 (e.symm f)) i = (MulAut.conj (e m) f) i
  rw [hsub, map_mul, map_mul, map_inv, _root_.MulEquiv.apply_symm_apply]
  rfl

/-- Given an isomorphism $e : \mathrm{Soc}(G) \simeq^* \prod_{i : \mathrm{Fin}\,k} S_i$ of the
socle of a group $G$ onto a finite product of nonabelian simple groups $S_i$, conjugation on
$\mathrm{Soc}(G)$ permutes the $k$ coordinate factors and induces a canonical homomorphism
`G →* Equiv.Perm (Fin k)`. -/
noncomputable def Subgroup.socleFactorPermHom {G : Type u} [Group G] {k : ℕ}
    {S : Fin k → Type u} [∀ i, Group (S i)] [∀ i, _root_.Group.IsNonabelianSimple (S i)]
    (e : _root_.Subgroup.socle G ≃* (∀ i, S i)) : G →* Equiv.Perm (Fin k) :=
  (autPermHom S).comp (socleToAutPi e)

/-- Every element of $\mathrm{Soc}(G)$ acts by inner automorphisms on each simple coordinate factor
and therefore lies in the kernel of `PaperLib.Subgroup.socleFactorPermHom e`. -/
theorem Subgroup.socle_le_ker_socleFactorPermHom {G : Type u} [Group G] {k : ℕ}
    {S : Fin k → Type u} [∀ i, Group (S i)] [∀ i, _root_.Group.IsNonabelianSimple (S i)]
    (e : _root_.Subgroup.socle G ≃* (∀ i, S i)) :
    _root_.Subgroup.socle G ≤ (Subgroup.socleFactorPermHom e).ker := by
  intro m hm
  rw [MonoidHom.mem_ker, Subgroup.socleFactorPermHom, MonoidHom.comp_apply,
    socleToAutPi_mem_socle e ⟨m, hm⟩]
  refine Equiv.ext fun i ↦ (coordFactor_eq_iff S).mp ?_
  rw [← map_coordFactor_eq]
  have hnorm : (coordFactor S i).Normal := coordFactor_normal S i
  ext x
  rw [_root_.Subgroup.mem_map]
  refine ⟨?_, fun hx ↦ ⟨MulAut.conj ((e ⟨m, hm⟩)⁻¹) x,
    hnorm.conj_mem x hx ((e ⟨m, hm⟩)⁻¹), ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩
    exact hnorm.conj_mem y hy (e ⟨m, hm⟩)
  · rw [map_inv (MulAut.conj (G := ∀ j, S j))]
    exact MulAut.apply_inv_self _ _ x

/-- When $G$ is finite with trivial solvable radical $R(G) = \bot$ and
$e : \mathrm{Soc}(G) \simeq^* \prod_{i : \mathrm{Fin}\,k} S_i$ is a decomposition into nonabelian
simple groups, the quotient of $K = \ker(\mathrm{socleFactorPermHom}\,e)$ by $\mathrm{Soc}(G)$
embeds injectively into $\prod_{i : \mathrm{Fin}\,k} \mathrm{Out}(S_i)$. -/
theorem Subgroup.exists_injective_quotient_socle_ker_socleFactorPermHom {G : Type u} [Group G]
    [Finite G] (hR : _root_.Subgroup.solvableRadical G = ⊥) {k : ℕ} {S : Fin k → Type u}
    [∀ i, Group (S i)] [∀ i, _root_.Group.IsNonabelianSimple (S i)]
    (e : _root_.Subgroup.socle G ≃* (∀ i, S i)) :
    ∃ φ : (↥(Subgroup.socleFactorPermHom e).ker ⧸
        (_root_.Subgroup.socle G).subgroupOf (Subgroup.socleFactorPermHom e).ker) →*
      (∀ i : Fin k, MulAut.OutAut (S i)), Function.Injective φ := by
  let K₁ := (Subgroup.socleFactorPermHom e).ker
  let liftKer : ↥K₁ →* ↥(autPermHom S).ker :=
    { toFun := fun x ↦ ⟨socleToAutPi e x.1, x.2⟩
      map_one' := Subtype.ext (map_one (socleToAutPi e))
      map_mul' := fun x y ↦ Subtype.ext (map_mul (socleToAutPi e) x.1 y.1) }
  let ψ : ↥K₁ →* (∀ i : Fin k, MulAut.OutAut (S i)) := (kerToOutAutPi S).comp liftKer
  have hker : (_root_.Subgroup.socle G).subgroupOf K₁ = ψ.ker := by
    ext x
    rw [_root_.Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · ext i
      change MulAut.outAutMk (S i) (kerCoordAut S x.2 i) = 1
      have hconj : kerCoordAut S x.2 i = MulAut.conj (e ⟨x.1, hx⟩ i) := by
        ext s
        change socleToAutPi e x.1 (MonoidHom.mulSingle S i s) i = _
        rw [socleToAutPi_mem_socle e ⟨x.1, hx⟩]
        classical
        simp [MulAut.conj_apply]
      rw [hconj, MulAut.outAutMk_conj]
    · have hall : ∀ i : Fin k, ∃ g : S i, kerCoordAut S x.2 i = MulAut.conj g := fun i ↦ by
        have hi : MulAut.outAutMk (S i) (kerCoordAut S x.2 i) = 1 := congrFun hx i
        rw [← MonoidHom.mem_ker, MulAut.ker_outAutMk, MulAut.mem_innerAut_iff] at hi
        obtain ⟨g, hg⟩ := hi
        exact ⟨g, hg.symm⟩
      choose g hg using hall
      have hα : socleToAutPi e x.1 = MulAut.conj g := by
        ext f i
        rw [apply_eq_kerCoordAut S x.2 f i, hg i]
        rfl
      let m : _root_.Subgroup.socle G := e.symm g
      have hm : socleToAutPi e m.1 = socleToAutPi e x.1 := by
        rw [socleToAutPi_mem_socle e m, _root_.MulEquiv.apply_symm_apply, hα]
      have hxm : m.1 = x.1 := socleToAutPi_injective hR e hm
      exact hxm ▸ m.2
  let eqv : (↥K₁ ⧸ (_root_.Subgroup.socle G).subgroupOf K₁) ≃* ↥ψ.range :=
    (QuotientGroup.quotientMulEquivOfEq hker).trans (QuotientGroup.quotientKerEquivRange ψ)
  exact ⟨ψ.range.subtype.comp eqv.toMonoidHom, Subtype.val_injective.comp eqv.injective⟩

end SimpleProdAut

/-! ### 3. Sylow $2$-Subgroup Derived-Length Drop on the Factor-Permutation Quotient -/

section SylowDerivedDrop

open scoped commutatorElement Pointwise

universe u

private lemma card_subgroupOf_sylow_normal {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [Finite G] (M : Subgroup G) [M.Normal] (P : Sylow p G) :
    Nat.card ↥((P : Subgroup G).subgroupOf M) = p ^ (Nat.card ↥M).factorization p := by
  let Q₀ : Sylow p ↥M := default
  obtain ⟨P₀, hP₀⟩ := Q₀.exists_comap_subtype_eq
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G P₀ P
  let eSub : ↥((P₀ : Subgroup G).subgroupOf M) ≃
      ↥(((g • P₀ : Sylow p G) : Subgroup G).subgroupOf M) :=
    { toFun := fun x ↦ ⟨MulAut.conjNormal g x.1, by
        rw [_root_.Subgroup.mem_subgroupOf, Sylow.coe_subgroup_smul]
        exact _root_.Subgroup.smul_mem_pointwise_smul x.1.1 (MulAut.conj g) (P₀ : Subgroup G) x.2⟩
      invFun := fun y ↦ ⟨MulAut.conjNormal g⁻¹ y.1, by
        rw [_root_.Subgroup.mem_subgroupOf]
        have h := _root_.Subgroup.smul_mem_pointwise_smul y.1.1 (MulAut.conj g⁻¹)
          ((g • P₀ : Sylow p G) : Subgroup G) y.2
        have hset : MulAut.conj g⁻¹ • ((g • P₀ : Sylow p G) : Subgroup G) = (P₀ : Subgroup G) := by
          rw [Sylow.coe_subgroup_smul, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
        rwa [hset] at h⟩
      left_inv := fun x ↦ Subtype.ext <| Subtype.ext <| by
        change g⁻¹ * (g * x.1.1 * g⁻¹) * g⁻¹⁻¹ = x.1.1; group
      right_inv := fun y ↦ Subtype.ext <| Subtype.ext <| by
        change g * (g⁻¹ * y.1.1 * g⁻¹⁻¹) * g⁻¹ = y.1.1; group }
  rw [← Nat.card_congr eSub, _root_.Subgroup.subgroupOf, hP₀]
  exact Q₀.card_eq_multiplicity

private noncomputable def sylowSubgroupOfNormal {p : ℕ} [Fact p.Prime] {G : Type u} [Group G]
    [Finite G] (M : Subgroup G) [M.Normal] (P : Sylow p G) : Sylow p ↥M :=
  Sylow.ofCard ((P : Subgroup G).subgroupOf M) (card_subgroupOf_sylow_normal M P)

private lemma coe_sylowSubgroupOfNormal {p : ℕ} [Fact p.Prime] {G : Type u} [Group G] [Finite G]
    (M : Subgroup G) [M.Normal] (P : Sylow p G) :
    (sylowSubgroupOfNormal M P : Subgroup ↥M) = (P : Subgroup G).subgroupOf M := rfl

private lemma exists_sylow_pi_eq {p k : ℕ} [hp : Fact p.Prime] (S : Fin k → Type u)
    [∀ i, Group (S i)] [∀ i, Finite (S i)] (Q : Sylow p (∀ i, S i)) :
    ∃ R : ∀ i, Sylow p (S i),
      (Q : Subgroup (∀ i, S i)) = _root_.Subgroup.pi Set.univ (fun i ↦ (R i : Subgroup (S i))) := by
  let P₀ : ∀ i, Sylow p (S i) := fun _ ↦ default
  let U : Subgroup (∀ i, S i) := _root_.Subgroup.pi Set.univ (fun i ↦ (P₀ i : Subgroup (S i)))
  have hU_pg : IsPGroup p ↥U := fun x ↦ by
    choose c hc using fun i ↦ (P₀ i).isPGroup ⟨x.1 i, x.2 i trivial⟩
    refine ⟨Finset.univ.sup c, Subtype.ext (funext fun i ↦ ?_)⟩
    have hle : c i ≤ Finset.univ.sup c := Finset.le_sup (Finset.mem_univ i)
    have hpow : x.1 i ^ p ^ c i = 1 := congrArg Subtype.val (hc i)
    change x.1 i ^ p ^ Finset.univ.sup c = 1
    rw [← Nat.add_sub_of_le hle, pow_add, pow_mul, hpow, one_pow]
  let eU : ↥U ≃ (∀ i, ↥(P₀ i)) :=
    { toFun := fun x i ↦ ⟨x.1 i, x.2 i trivial⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).1, fun i _ ↦ (f i).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hU_card : Nat.card ↥U = ∏ i : Fin k, Nat.card ↥(P₀ i) :=
    (Nat.card_congr eU).trans Nat.card_pi
  have hU_idx_eq : U.index = ∏ i : Fin k, (P₀ i : Subgroup (S i)).index := by
    apply mul_left_cancel₀ (Nat.card_pos (α := ↥U)).ne'
    rw [U.card_mul_index, hU_card, ← Finset.prod_mul_distrib]
    have hstep : ∀ i : Fin k,
        Nat.card ↥(P₀ i) * (P₀ i : Subgroup (S i)).index = Nat.card (S i) :=
      fun i ↦ (P₀ i : Subgroup (S i)).card_mul_index
    simp_rw [hstep]
    exact Nat.card_pi
  have hU_ndvd : ¬ p ∣ U.index := by
    rw [hU_idx_eq]
    have hprod : ∀ s : Finset (Fin k), ¬ p ∣ ∏ i ∈ s, (P₀ i : Subgroup (S i)).index := by
      classical
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hp.out.not_dvd_one
      | insert i s hins ih =>
        rw [Finset.prod_insert hins]
        exact hp.out.not_dvd_mul (P₀ i).not_dvd_index ih
    exact hprod Finset.univ
  let U_syl : Sylow p (∀ i, S i) := hU_pg.toSylow hU_ndvd
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (∀ i, S i) U_syl Q
  refine ⟨fun i ↦ g i • P₀ i, ?_⟩
  rw [← hg, Sylow.coe_subgroup_smul]
  change MulAut.conj g • U = _
  ext f
  rw [_root_.Subgroup.mem_pointwise_smul_iff_inv_smul_mem, _root_.Subgroup.mem_pi,
    _root_.Subgroup.mem_pi]
  refine forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
  change ((MulAut.conj g)⁻¹ f) i ∈ (P₀ i : Subgroup (S i)) ↔
    f i ∈ MulAut.conj (g i) • (P₀ i : Subgroup (S i))
  rw [_root_.Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  rfl

@[ext]
private structure Char2Act {H A : Type*} [Group H] [Group A] (β : H →* MulAut A) where
  hom : A →* Multiplicative (ZMod 2)

private instance instGroupChar2Act {H A : Type*} [Group H] [Group A] (β : H →* MulAut A) :
    Group (Char2Act β) where
  one := ⟨1⟩
  mul f g :=
    ⟨{ toFun := fun a ↦ f.hom a * g.hom a
       map_one' := by simp
       map_mul' := fun a b ↦ by simp [mul_mul_mul_comm] }⟩
  inv f := f
  one_mul f := by ext a; exact one_mul (f.hom a)
  mul_one f := by ext a; exact mul_one (f.hom a)
  mul_assoc f g h := by ext a; exact mul_assoc (f.hom a) (g.hom a) (h.hom a)
  inv_mul_cancel f := by
    ext a
    exact (by decide : ∀ x : Multiplicative (ZMod 2), x * x = 1) (f.hom a)

private instance instFiniteChar2Act {H A : Type*} [Group H] [Group A] [Finite A]
    (β : H →* MulAut A) : Finite (Char2Act β) :=
  Finite.of_injective (fun f : Char2Act β ↦ (f.hom : A → Multiplicative (ZMod 2)))
    fun _ _ h ↦ Char2Act.ext (DFunLike.ext_iff.mpr (congrFun h))

private def char2ActSmul {H A : Type*} [Group H] [Group A] (β : H →* MulAut A) (h : H)
    (f : Char2Act β) : Char2Act β :=
  ⟨f.hom.comp (β h⁻¹).toMonoidHom⟩

private instance instMulActionChar2Act {H A : Type*} [Group H] [Group A] (β : H →* MulAut A) :
    MulAction H (Char2Act β) where
  smul := char2ActSmul β
  one_smul f := by
    refine Char2Act.ext (DFunLike.ext _ _ fun a ↦ ?_)
    change f.hom (β (1 : H)⁻¹ a) = f.hom a
    simp
  mul_smul h₁ h₂ f := by
    refine Char2Act.ext (DFunLike.ext _ _ fun a ↦ ?_)
    change f.hom (β (h₁ * h₂)⁻¹ a) = f.hom (β h₂⁻¹ (β h₁⁻¹ a))
    rw [mul_inv_rev, map_mul]
    rfl

private lemma exists_nontrivial_hom_zmod2 {A : Type*} [Group A] [Finite A] (hA : IsPGroup 2 A)
    [Nontrivial A] : ∃ φ₀ : A →* Multiplicative (ZMod 2), φ₀ ≠ 1 := by
  classical
  have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn_pos, hcardA⟩ := hA.nontrivial_iff_card.mp inferInstance
  have hdvd : 2 ^ (n - 1) ∣ Nat.card A := hcardA ▸ pow_dvd_pow 2 (Nat.sub_le n 1)
  obtain ⟨M₀, hM₀_card⟩ := Sylow.exists_subgroup_card_pow_prime 2 hdvd
  have hM₀_idx : M₀.index = 2 := by
    apply mul_left_cancel₀ (pow_ne_zero (n - 1) (by decide : 2 ≠ 0))
    rw [← hM₀_card, M₀.card_mul_index, hcardA, hM₀_card, ← pow_succ, Nat.sub_add_cancel hn_pos]
  have hM₀_norm : M₀.Normal := _root_.Subgroup.normal_of_index_eq_two hM₀_idx
  have hQ_card : Nat.card (A ⧸ M₀) = 2 := M₀.index_eq_card.symm.trans hM₀_idx
  let _ : Fintype (A ⧸ M₀) := Fintype.ofFinite (A ⧸ M₀)
  have hF_card : Fintype.card (A ⧸ M₀) = 2 := Nat.card_eq_fintype_card.symm.trans hQ_card
  have hquot_eq : ∀ x y : A ⧸ M₀, x ≠ 1 → y ≠ 1 → x = y := fun x y hx1 hy1 ↦ by
    by_contra hxy
    have h1x : (1 : A ⧸ M₀) ∉ ({x, y} : Finset (A ⧸ M₀)) := by simp [hx1.symm, hy1.symm]
    have hcard3 : ({1, x, y} : Finset (A ⧸ M₀)).card = 3 := by
      rw [Finset.card_insert_of_notMem h1x, Finset.card_pair hxy]
    have hle : ({1, x, y} : Finset (A ⧸ M₀)).card ≤ Fintype.card (A ⧸ M₀) :=
      Finset.card_le_univ _
    omega
  let qHom : (A ⧸ M₀) →* Multiplicative (ZMod 2) :=
    { toFun := fun x ↦ if x = 1 then 1 else Multiplicative.ofAdd 1
      map_one' := by simp
      map_mul' := fun x y ↦ by
        by_cases hx : x = 1
        · simp [hx]
        · by_cases hy : y = 1
          · simp [hy]
          · have heq : x = y⁻¹ := hquot_eq x y⁻¹ hx (inv_ne_one.mpr hy)
            simp only [hx, hy, ↓reduceIte]
            rw [heq, inv_mul_cancel]
            simp only [↓reduceIte]
            decide }
  let φ₀ : A →* Multiplicative (ZMod 2) := qHom.comp (QuotientGroup.mk' M₀)
  have hQ_nt : Nontrivial (A ⧸ M₀) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨q₀, hq₀⟩ := exists_ne (1 : A ⧸ M₀)
  obtain ⟨a₀, rfl⟩ := QuotientGroup.mk'_surjective M₀ q₀
  refine ⟨φ₀, fun h1 ↦ ?_⟩
  have hev : φ₀ a₀ = 1 := DFunLike.congr_fun h1 a₀
  simp only [φ₀, qHom, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk, hq₀,
    ↓reduceIte] at hev
  exact (by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) hev

private lemma exists_invariant_hom_zmod2 {H A : Type*} [Group H] (hH : IsPGroup 2 H)
    [Group A] [Finite A] (hA : IsPGroup 2 A) [Nontrivial A] (β : H →* MulAut A) :
    ∃ χ₀ : A →* Multiplicative (ZMod 2),
      Function.Surjective χ₀ ∧ ∀ (h : H) (a : A), χ₀ (β h a) = χ₀ a := by
  have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨φ₀, hφ₀⟩ := exists_nontrivial_hom_zmod2 hA
  have hpgC : IsPGroup 2 (Char2Act β) := fun f ↦
    ⟨1, Char2Act.ext <| DFunLike.ext _ _ fun a ↦
      (by decide : ∀ x : Multiplicative (ZMod 2), x ^ 2 ^ 1 = 1) (f.hom a)⟩
  have hntC : Nontrivial (Char2Act β) :=
    ⟨⟨1⟩, ⟨φ₀⟩, fun h ↦ hφ₀ (congrArg Char2Act.hom h).symm⟩
  obtain ⟨m, hm_pos, hcardC⟩ := hpgC.nontrivial_iff_card.mp hntC
  have hdvd : 2 ∣ Nat.card (Char2Act β) := hcardC ▸ dvd_pow_self 2 hm_pos.ne'
  have hfix1 : (1 : Char2Act β) ∈ MulAction.fixedPoints H (Char2Act β) := fun _ ↦
    Char2Act.ext <| DFunLike.ext _ _ fun _ ↦ rfl
  obtain ⟨b, hb_fix, hb_ne⟩ :=
    hH.exists_fixed_point_of_prime_dvd_card_of_fixed_point (Char2Act β) hdvd hfix1
  have hb_ne1 : b.hom ≠ 1 := fun h1 ↦ hb_ne (Char2Act.ext h1).symm
  have hex_a₁ : ∃ a₁ : A, b.hom a₁ ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hb_ne1 (DFunLike.ext _ _ hall)
  obtain ⟨a₁, ha₁⟩ := hex_a₁
  refine ⟨b.hom, fun y ↦ ?_, fun h a ↦ ?_⟩
  · by_cases hy : y = 1
    · exact ⟨1, hy ▸ map_one b.hom⟩
    · refine ⟨a₁, ?_⟩
      generalize b.hom a₁ = d at ha₁ ⊢
      revert y d
      decide
  · have hfix := DFunLike.congr_fun (congrArg Char2Act.hom (hb_fix h⁻¹)) a
    change (char2ActSmul β h⁻¹ b).hom a = b.hom a at hfix
    simpa only [char2ActSmul, inv_inv, MonoidHom.comp_apply,
      _root_.MulEquiv.coe_toMonoidHom] using hfix

@[ext]
private structure SocleIdx {G : Type u} [Group G] {k : ℕ} {S : Fin k → Type u}
    [∀ i, Group (S i)] [∀ i, _root_.Group.IsNonabelianSimple (S i)]
    (e : _root_.Subgroup.socle G ≃* (∀ i, S i)) (P : Subgroup G) where
  idx : Fin k

private noncomputable def socleIdxSmul {G : Type u} [Group G] {k : ℕ} {S : Fin k → Type u}
    [∀ i, Group (S i)] [∀ i, _root_.Group.IsNonabelianSimple (S i)]
    (e : _root_.Subgroup.socle G ≃* (∀ i, S i)) (P : Subgroup G) (p : ↥P)
    (x : SocleIdx e P) : SocleIdx e P :=
  ⟨Subgroup.socleFactorPermHom e p.1 x.idx⟩

private noncomputable instance instMulActionSocleIdx {G : Type u} [Group G] {k : ℕ}
    {S : Fin k → Type u} [∀ i, Group (S i)] [∀ i, _root_.Group.IsNonabelianSimple (S i)]
    (e : _root_.Subgroup.socle G ≃* (∀ i, S i)) (P : Subgroup G) :
    MulAction ↥P (SocleIdx e P) where
  smul := socleIdxSmul e P
  one_smul x := by
    refine SocleIdx.ext ?_
    change Subgroup.socleFactorPermHom e (1 : ↥P).1 x.idx = x.idx
    simp
  mul_smul p₁ p₂ x := by
    refine SocleIdx.ext ?_
    change Subgroup.socleFactorPermHom e (p₁ * p₂).1 x.idx =
      Subgroup.socleFactorPermHom e p₁.1 (Subgroup.socleFactorPermHom e p₂.1 x.idx)
    simp

private instance instFiniteSocleIdx {G : Type u} [Group G] {k : ℕ} {S : Fin k → Type u}
    [∀ i, Group (S i)] [∀ i, _root_.Group.IsNonabelianSimple (S i)]
    (e : _root_.Subgroup.socle G ≃* (∀ i, S i)) (P : Subgroup G) :
    Finite (SocleIdx e P) :=
  Finite.of_injective SocleIdx.idx fun _ _ h ↦ SocleIdx.ext h

private lemma socleToAutPi_mulSingle_eq {G : Type u} [Group G] {k : ℕ} {S : Fin k → Type u}
    [∀ i, Group (S i)] [∀ i, _root_.Group.IsNonabelianSimple (S i)]
    (e : _root_.Subgroup.socle G ≃* (∀ i, S i)) (g : G) (i : Fin k) (s : S i) :
    socleToAutPi e g (MonoidHom.mulSingle S i s) =
      MonoidHom.mulSingle S (Subgroup.socleFactorPermHom e g i)
        (socleToAutPi e g (MonoidHom.mulSingle S i s) (Subgroup.socleFactorPermHom e g i)) := by
  classical
  have hmem : socleToAutPi e g (MonoidHom.mulSingle S i s) ∈
      coordFactor S (Subgroup.socleFactorPermHom e g i) := by
    rw [Subgroup.socleFactorPermHom, MonoidHom.comp_apply, ← map_coordFactor_eq]
    exact _root_.Subgroup.mem_map_of_mem _ ⟨s, rfl⟩
  obtain ⟨t, ht⟩ := hmem
  have hti : t = socleToAutPi e g (MonoidHom.mulSingle S i s)
      (Subgroup.socleFactorPermHom e g i) := by
    simpa using congrFun ht (Subgroup.socleFactorPermHom e g i)
  rw [← hti, ht]

private lemma socleToAutPi_apply_perm {G : Type u} [Group G] {k : ℕ} {S : Fin k → Type u}
    [∀ i, Group (S i)] [∀ i, _root_.Group.IsNonabelianSimple (S i)]
    (e : _root_.Subgroup.socle G ≃* (∀ i, S i)) (g : G) (f : ∀ j, S j) (i : Fin k) :
    socleToAutPi e g f (Subgroup.socleFactorPermHom e g i) =
      socleToAutPi e g (MonoidHom.mulSingle S i (f i)) (Subgroup.socleFactorPermHom e g i) := by
  classical
  let i' := Subgroup.socleFactorPermHom e g i
  let M_compl : Subgroup (∀ j, S j) := (_root_.Pi.evalMonoidHom S i').ker
  have hM_norm : M_compl.Normal := inferInstance
  let N_pre : Subgroup (∀ j, S j) := M_compl.comap (socleToAutPi e g).toMonoidHom
  have hN_norm : N_pre.Normal := hM_norm.comap (socleToAutPi e g).toMonoidHom
  let w : ∀ j, S j := Function.update f i 1
  have hw_mem : w ∈ N_pre := by
    rw [Pi.mem_normal_iff_forall_ne_one N_pre w]
    intro j hj_ne
    have hji : j ≠ i := fun hjeq ↦ hj_ne (by subst hjeq; simp [w])
    have hji' : Subgroup.socleFactorPermHom e g j ≠ i' :=
      fun heq ↦ hji ((Subgroup.socleFactorPermHom e g).injective heq)
    rintro _ ⟨t, rfl⟩
    change socleToAutPi e g (MonoidHom.mulSingle S j t) i' = 1
    rw [socleToAutPi_mulSingle_eq e g j t]
    simp [hji'.symm]
  have hfw : f = MonoidHom.mulSingle S i (f i) * w := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [w]
    · simp [w, hj]
  have hgw : socleToAutPi e g w i' = 1 := hw_mem
  conv_lhs => rw [hfw, map_mul (socleToAutPi e g), _root_.Pi.mul_apply, hgw, mul_one]

/-- Let $G$ be a finite group whose socle decomposes via $e : \mathrm{Soc}(G) \simeq^*
\prod_{i : \mathrm{Fin}\,k} S_i$ into finite nonabelian simple groups $S_i$ of even cardinality.
If every Sylow $2$-subgroup $P$ of $G$ satisfies $\mathrm{derivedLength}(P) \le d + 1$, then every
Sylow $2$-subgroup $Q$ of $G / \ker(\mathrm{socleFactorPermHom}\,e)$ satisfies
$\mathrm{derivedLength}(Q) \le d$. -/
theorem Subgroup.derivedLength_sylow_two_quotient_ker_socleFactorPermHom_le {G : Type u} [Group G]
    [Finite G] {k : ℕ} {S : Fin k → Type u} [∀ i, Group (S i)] [∀ i, Finite (S i)]
    [∀ i, _root_.Group.IsNonabelianSimple (S i)] (hEven : ∀ i, Even (Nat.card (S i)))
    (e : _root_.Subgroup.socle G ≃* (∀ i, S i)) {d : ℕ}
    (hd : ∀ P : Sylow 2 G, _root_.Group.derivedLength P ≤ d + 1)
    (Q : Sylow 2 (G ⧸ (Subgroup.socleFactorPermHom e).ker)) :
    _root_.Group.derivedLength Q ≤ d := by
  classical
  have hp2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K₁ := (Subgroup.socleFactorPermHom e).ker
  let P : Sylow 2 G := default
  let P₀ : Subgroup G := (P : Subgroup G)
  let Pbar : Sylow 2 (G ⧸ K₁) := P.mapSurjective (QuotientGroup.mk'_surjective K₁)
  rw [← (Sylow.equiv Pbar Q).derivedLength_eq]
  have hPbar_nilp : _root_.Group.IsNilpotent ↥(Pbar : Subgroup (G ⧸ K₁)) :=
    Pbar.isPGroup.isNilpotent
  rw [_root_.Group.derivedLength_le_iff]
  let qP : ↥P₀ →* ↥(Pbar : Subgroup (G ⧸ K₁)) :=
    ((QuotientGroup.mk' K₁).comp P₀.subtype).codRestrict (Pbar : Subgroup (G ⧸ K₁))
      fun x ↦ _root_.Subgroup.mem_map_of_mem _ x.2
  have hqP_surj : Function.Surjective qP := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, hx, rfl⟩ := _root_.Subgroup.mem_map.mp (show y ∈ P₀.map _ from hy)
    exact ⟨⟨x, hx⟩, rfl⟩
  rw [← _root_.Subgroup.map_derivedSeries_eq hqP_surj d, _root_.Subgroup.map_eq_bot_iff]
  by_contra hnot_le
  have hex_x₀ : ∃ x₀ ∈ _root_.Subgroup.derivedSeries ↥P₀ d, (x₀.1 : G) ∉ K₁ := by
    by_contra hall
    push Not at hall
    exact hnot_le fun x hx ↦ Subtype.ext ((QuotientGroup.eq_one_iff x.1).mpr (hall x hx))
  obtain ⟨x₀, hx₀, hx₀K⟩ := hex_x₀
  have hex_i₀ : ∃ i₀ : Fin k, Subgroup.socleFactorPermHom e x₀.1 i₀ ≠ i₀ := by
    by_contra hall
    push Not at hall
    exact hx₀K (Equiv.ext hall)
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  let M := _root_.Subgroup.socle G
  let Q_M : Sylow 2 ↥M := sylowSubgroupOfNormal M P
  let Q_Pi : Sylow 2 (∀ i, S i) := Q_M.mapSurjective (f := e.toMonoidHom) e.surjective
  obtain ⟨R, hR_eq⟩ := exists_sylow_pi_eq S Q_Pi
  have hmem_QPi : ∀ f : ∀ i, S i,
      (e.symm f : G) ∈ P₀ ↔ ∀ i, f i ∈ (R i : Subgroup (S i)) := fun f ↦ by
    have h1 : (e.symm f : G) ∈ P₀ ↔ f ∈ (Q_Pi : Subgroup (∀ i, S i)) := by
      change (e.symm f) ∈ P₀.subgroupOf M ↔ f ∈ (Q_M : Subgroup ↥M).map e.toMonoidHom
      rw [coe_sylowSubgroupOfNormal, _root_.Subgroup.mem_map]
      exact ⟨fun h ↦ ⟨e.symm f, h, e.apply_symm_apply f⟩,
        fun ⟨m, hm, hmf⟩ ↦ by
          have hm_eq : e.symm f = m := e.injective (by rw [e.apply_symm_apply]; exact hmf.symm)
          rwa [hm_eq]⟩
    rw [h1, hR_eq, _root_.Subgroup.mem_pi]
    exact forall_congr' fun i ↦ ⟨fun h ↦ h trivial, fun h _ ↦ h⟩
  have hmaps_QPi : ∀ (p : ↥P₀) {f : ∀ i, S i},
      (∀ i, f i ∈ (R i : Subgroup (S i))) →
      ∀ i, socleToAutPi e p.1 f i ∈ (R i : Subgroup (S i)) := fun p {f} hf ↦ by
    rw [← hmem_QPi] at hf ⊢
    have hsub : e.symm (socleToAutPi e p.1 f) = _root_.Subgroup.socleConjHom G p.1 (e.symm f) := by
      change e.symm (e (_root_.Subgroup.socleConjHom G p.1 (e.symm f))) = _
      exact e.symm_apply_apply _
    rw [hsub, _root_.Subgroup.socleConjHom_apply_coe]
    exact P₀.mul_mem (P₀.mul_mem p.2 hf) (P₀.inv_mem p.2)
  let idx0 : SocleIdx e P₀ := ⟨i₀⟩
  let Stab := MulAction.stabilizer ↥P₀ idx0
  have hstab_apply : ∀ (h : ↥Stab) (r : ↥(R i₀)),
      socleToAutPi e h.1.1 (MonoidHom.mulSingle S i₀ r.1) =
        MonoidHom.mulSingle S i₀
          (socleToAutPi e h.1.1 (MonoidHom.mulSingle S i₀ r.1) i₀) := fun h r ↦ by
    have hh : Subgroup.socleFactorPermHom e h.1.1 i₀ = i₀ :=
      congrArg SocleIdx.idx (show h.1 • idx0 = idx0 from h.2)
    have hm := socleToAutPi_mulSingle_eq e h.1.1 i₀ r.1
    rwa [hh] at hm
  have hRi₀_mem : ∀ (p : ↥P₀) (r : ↥(R i₀)),
      socleToAutPi e p.1 (MonoidHom.mulSingle S i₀ r.1) i₀ ∈ (R i₀ : Subgroup (S i₀)) :=
    fun p r ↦ hmaps_QPi p (fun j ↦ by
      by_cases hj : j = i₀
      · subst hj; simp
      · simp [hj]) i₀
  let stabToAut : ↥Stab →* MulAut ↥(R i₀) :=
    { toFun := fun h ↦
        { toFun := fun r ↦ ⟨socleToAutPi e h.1.1 (MonoidHom.mulSingle S i₀ r.1) i₀,
            hRi₀_mem h.1 r⟩
          invFun := fun r ↦ ⟨socleToAutPi e (h⁻¹).1.1 (MonoidHom.mulSingle S i₀ r.1) i₀,
            hRi₀_mem (h⁻¹).1 r⟩
          left_inv := fun r ↦ Subtype.ext <| by
            dsimp only
            rw [← hstab_apply h r]
            have hinv : socleToAutPi e (h⁻¹).1.1 = (socleToAutPi e h.1.1)⁻¹ :=
              map_inv (socleToAutPi e) h.1.1
            rw [hinv, MulAut.inv_apply_self]
            simp
          right_inv := fun r ↦ Subtype.ext <| by
            dsimp only
            rw [← hstab_apply h⁻¹ r]
            have hinv : socleToAutPi e (h⁻¹).1.1 = (socleToAutPi e h.1.1)⁻¹ :=
              map_inv (socleToAutPi e) h.1.1
            rw [hinv, MulAut.apply_inv_self]
            simp
          map_mul' := fun r₁ r₂ ↦ Subtype.ext <| by
            change socleToAutPi e h.1.1 (MonoidHom.mulSingle S i₀ (r₁.1 * r₂.1)) i₀ =
              socleToAutPi e h.1.1 (MonoidHom.mulSingle S i₀ r₁.1) i₀ *
                socleToAutPi e h.1.1 (MonoidHom.mulSingle S i₀ r₂.1) i₀
            rw [map_mul (MonoidHom.mulSingle S i₀), map_mul (socleToAutPi e h.1.1),
              _root_.Pi.mul_apply] }
      map_one' := _root_.MulEquiv.ext fun r ↦ Subtype.ext <| by
        change socleToAutPi e (1 : G) (MonoidHom.mulSingle S i₀ r.1) i₀ = r.1
        rw [map_one]; simp
      map_mul' := fun h₁ h₂ ↦ _root_.MulEquiv.ext fun r ↦ Subtype.ext <| by
        change socleToAutPi e (h₁.1.1 * h₂.1.1) (MonoidHom.mulSingle S i₀ r.1) i₀ =
          socleToAutPi e h₁.1.1 (MonoidHom.mulSingle S i₀
            (socleToAutPi e h₂.1.1 (MonoidHom.mulSingle S i₀ r.1) i₀)) i₀
        rw [← hstab_apply h₂ r, map_mul]; rfl }
  have hRi₀_nt : Nontrivial ↥(R i₀) :=
    (_root_.Subgroup.nontrivial_iff_ne_bot (R i₀ : Subgroup (S i₀))).mpr
      ((R i₀).ne_bot_of_dvd_card (even_iff_two_dvd.mp (hEven i₀)))
  obtain ⟨χ₀, hχ₀_surj, hχ₀_inv⟩ :=
    exists_invariant_hom_zmod2 (P.isPGroup.to_subgroup Stab) (R i₀).isPGroup stabToAut
  let Δ := MulAction.orbit ↥P₀ idx0
  let rep (δ : Δ) : ↥P₀ := Classical.choose δ.2
  have hrep_smul : ∀ δ : Δ, rep δ • idx0 = δ.1 := fun δ ↦ Classical.choose_spec δ.2
  let Q_P : Subgroup ↥P₀ := M.subgroupOf P₀
  have hQP_norm : Q_P.Normal := _root_.Subgroup.normal_subgroupOf
  let projRi0 : ↥Q_P →* ↥(R i₀) :=
    { toFun := fun q ↦ ⟨e ⟨q.1.1, q.2⟩ i₀,
        (hmem_QPi (e ⟨q.1.1, q.2⟩)).mp (by rw [e.symm_apply_apply]; exact q.1.2) i₀⟩
      map_one' := Subtype.ext (by change e 1 i₀ = 1; simp)
      map_mul' := fun q₁ q₂ ↦ Subtype.ext
        (by change e (⟨q₁.1.1, q₁.2⟩ * ⟨q₂.1.1, q₂.2⟩) i₀ = _; simp) }
  let conjQP (p : ↥P₀) : ↥Q_P →* ↥Q_P :=
    { toFun := fun q ↦ ⟨p * q.1 * p⁻¹, hQP_norm.conj_mem q.1 q.2 p⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun q₁ q₂ ↦ Subtype.ext (by simp [mul_assoc]) }
  let θ : ↥Q_P → (Δ → ZMod 2) := fun q δ ↦
    Multiplicative.toAdd (χ₀ (projRi0 (conjQP (rep δ)⁻¹ q)))
  have hθ_zero : θ 1 = 0 := by ext δ; simp [θ]
  have hθ_mul : ∀ q₁ q₂ : ↥Q_P, θ (q₁ * q₂) = θ q₁ + θ q₂ := fun q₁ q₂ ↦ by
    ext δ; simp [θ, ← toAdd_mul]
  have hconjQP_mul : ∀ (p₁ p₂ : ↥P₀) (q : ↥Q_P),
      conjQP (p₁ * p₂) q = conjQP p₁ (conjQP p₂ q) := fun p₁ p₂ q ↦
    Subtype.ext <| Subtype.ext <| by
      change (p₁.1 * p₂.1) * q.1.1 * (p₁.1 * p₂.1)⁻¹ = p₁.1 * (p₂.1 * q.1.1 * p₂.1⁻¹) * p₁.1⁻¹
      group
  have hproj_stab : ∀ (h : ↥Stab) (u : ↥Q_P),
      projRi0 (conjQP h.1 u) = stabToAut h (projRi0 u) := fun h u ↦ Subtype.ext <| by
    have hh : Subgroup.socleFactorPermHom e h.1.1 i₀ = i₀ :=
      congrArg SocleIdx.idx (show h.1 • idx0 = idx0 from h.2)
    have he_conj : e ⟨(conjQP h.1 u).1.1, (conjQP h.1 u).2⟩ =
        socleToAutPi e h.1.1 (e ⟨u.1.1, u.2⟩) := by
      have hsc : _root_.Subgroup.socleConjHom G h.1.1 (e.symm (e ⟨u.1.1, u.2⟩)) =
          ⟨(conjQP h.1 u).1.1, (conjQP h.1 u).2⟩ := by
        rw [e.symm_apply_apply]
        exact Subtype.ext (_root_.Subgroup.socleConjHom_apply_coe h.1.1 ⟨u.1.1, u.2⟩)
      exact (congrArg e hsc).symm
    change e ⟨(conjQP h.1 u).1.1, (conjQP h.1 u).2⟩ i₀ =
      socleToAutPi e h.1.1 (MonoidHom.mulSingle S i₀ (e ⟨u.1.1, u.2⟩ i₀)) i₀
    rw [he_conj]
    have hap := socleToAutPi_apply_perm e h.1.1 (e ⟨u.1.1, u.2⟩) i₀
    rwa [hh] at hap
  have hθ_conj : ∀ (p : ↥P₀) (q : ↥Q_P),
      θ (conjQP p q) = permAct p (θ q) := fun p q ↦ by
    ext δ
    simp only [θ, permAct_apply]
    let δ' : Δ := p⁻¹ • δ
    have hstab_mem : (rep δ)⁻¹ * p * rep δ' ∈ Stab := by
      change ((rep δ)⁻¹ * p * rep δ') • idx0 = idx0
      rw [mul_smul, mul_smul, hrep_smul δ',
        show p • δ'.1 = δ.1 from congrArg Subtype.val (smul_inv_smul p δ),
        ← hrep_smul δ, inv_smul_smul]
    let hst : ↥Stab := ⟨(rep δ)⁻¹ * p * rep δ', hstab_mem⟩
    have hgrp : (rep δ)⁻¹ * p = hst.1 * (rep δ')⁻¹ := by dsimp only [hst]; group
    rw [← hconjQP_mul (rep δ)⁻¹ p q, hgrp, hconjQP_mul hst.1 (rep δ')⁻¹ q,
      hproj_stab hst (conjQP (rep δ')⁻¹ q), hχ₀_inv hst]
  let _ : Fintype Δ := Fintype.ofFinite Δ
  obtain ⟨r₁, hr₁⟩ := hχ₀_surj (Multiplicative.ofAdd 1)
  have hsingle_mem : ∀ j : Fin k,
      MonoidHom.mulSingle S i₀ r₁.1 j ∈ (R j : Subgroup (S j)) := fun j ↦ by
    by_cases hj : j = i₀
    · subst hj; simp
    · simp [hj]
  let m₁ : _root_.Subgroup.socle G := e.symm (MonoidHom.mulSingle S i₀ r₁.1)
  let q₁ : ↥Q_P := ⟨⟨m₁.1, (hmem_QPi _).mpr hsingle_mem⟩, m₁.2⟩
  have hθ_ind : ∀ δ₀ : Δ, ∃ q : ↥Q_P, θ q = fun δ ↦ if δ = δ₀ then 1 else 0 := fun δ₀ ↦ by
    refine ⟨conjQP (rep δ₀) q₁, ?_⟩
    ext δ
    simp only [θ, ← hconjQP_mul]
    let g0 : ↥P₀ := (rep δ)⁻¹ * rep δ₀
    have he_val : e ⟨(conjQP g0 q₁).1.1, (conjQP g0 q₁).2⟩ =
        socleToAutPi e g0.1 (MonoidHom.mulSingle S i₀ r₁.1) := by
      have hsc : (⟨(conjQP g0 q₁).1.1, (conjQP g0 q₁).2⟩ : _root_.Subgroup.socle G) =
          _root_.Subgroup.socleConjHom G g0.1 m₁ :=
        Subtype.ext (_root_.Subgroup.socleConjHom_apply_coe g0.1 m₁).symm
      exact congrArg e hsc
    by_cases hδ : δ = δ₀
    · subst hδ
      simp only [↓reduceIte]
      have hg0 : g0 = 1 := inv_mul_cancel (rep δ)
      change Multiplicative.toAdd (χ₀ (projRi0 (conjQP g0 q₁))) = 1
      rw [hg0]
      have hproj1 : projRi0 (conjQP 1 q₁) = r₁ := Subtype.ext <| by
        change e ⟨(conjQP 1 q₁).1.1, _⟩ i₀ = r₁.1
        have hq_eq : (⟨(conjQP 1 q₁).1.1, (conjQP 1 q₁).2⟩ : _root_.Subgroup.socle G) = m₁ := by
          ext; simp [conjQP, q₁]
        rw [hq_eq, e.apply_symm_apply]
        simp
      rw [hproj1, hr₁, toAdd_ofAdd]
    · simp only [hδ, ↓reduceIte]
      have hj_ne : Subgroup.socleFactorPermHom e g0.1 i₀ ≠ i₀ := fun heq ↦ hδ <| Subtype.ext <| by
        have hact : g0 • idx0 = idx0 := SocleIdx.ext heq
        have h1 : rep δ₀ • idx0 = rep δ • idx0 := by
          dsimp only [g0] at hact
          rw [mul_smul, inv_smul_eq_iff] at hact
          exact hact
        rwa [hrep_smul δ₀, hrep_smul δ, eq_comm] at h1
      have hproj0 : projRi0 (conjQP g0 q₁) = 1 := Subtype.ext <| by
        change e ⟨(conjQP g0 q₁).1.1, _⟩ i₀ = 1
        rw [he_val, socleToAutPi_mulSingle_eq]
        exact _root_.Pi.mulSingle_eq_of_ne hj_ne.symm _
      change Multiplicative.toAdd (χ₀ (projRi0 (conjQP g0 q₁))) = 0
      rw [hproj0, map_one, toAdd_one]
  have hθ_surj : Function.Surjective θ := fun v ↦ by
    have hfinset : ∀ s : Finset Δ, ∃ q : ↥Q_P,
        θ q = fun δ ↦ if δ ∈ s then v δ else 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty => refine ⟨1, ?_⟩; ext δ; simp [hθ_zero]
      | insert δ₀ s hnotMem ihs =>
        obtain ⟨q_s, hqs⟩ := ihs
        obtain ⟨q_0, hq0⟩ := hθ_ind δ₀
        by_cases hv0 : v δ₀ = 0
        · refine ⟨q_s, ?_⟩
          ext δ
          rw [hqs]
          by_cases hδ : δ = δ₀
          · subst hδ; simp [hv0, hnotMem]
          · simp [hδ]
        · have hv1 : v δ₀ = 1 := (by decide : ∀ c : ZMod 2, c ≠ 0 → c = 1) (v δ₀) hv0
          refine ⟨q_0 * q_s, ?_⟩
          ext δ
          rw [hθ_mul, _root_.Pi.add_apply, hq0, hqs]
          by_cases hδ : δ = δ₀
          · subst hδ; simp [hv1, hnotMem]
          · simp [hδ]
    obtain ⟨q, hq⟩ := hfinset Finset.univ
    refine ⟨q, ?_⟩
    ext δ
    simpa using congrFun hq δ
  have hrealize : ∀ (m : ℕ) {v : Δ → ZMod 2}, v ∈ permDerivedSubspace ↥P₀ Δ m →
      ∃ q : ↥Q_P, (q.1 : ↥P₀) ∈ _root_.Subgroup.derivedSeries ↥P₀ m ∧ θ q = v := by
    intro m
    induction m with
    | zero =>
      intro v _
      obtain ⟨q, rfl⟩ := hθ_surj v
      exact ⟨q, _root_.Subgroup.mem_top _, rfl⟩
    | succ m ihm =>
      let S_sub : AddSubgroup (Δ → ZMod 2) :=
        { carrier :=
            {v | ∃ q : ↥Q_P, (q.1 : ↥P₀) ∈ _root_.Subgroup.derivedSeries ↥P₀ (m + 1) ∧ θ q = v}
          zero_mem' := ⟨1, (_root_.Subgroup.derivedSeries ↥P₀ (m + 1)).one_mem, hθ_zero⟩
          add_mem' := fun ⟨qa, hqa, h1⟩ ⟨qb, hqb, h2⟩ ↦
            ⟨qa * qb, (_root_.Subgroup.derivedSeries ↥P₀ (m + 1)).mul_mem hqa hqb,
              by rw [hθ_mul, h1, h2]⟩
          neg_mem' := fun ⟨q, hq, h1⟩ ↦
            ⟨q⁻¹, (_root_.Subgroup.derivedSeries ↥P₀ (m + 1)).inv_mem hq, by
              have hinv := hθ_mul q⁻¹ q
              rw [inv_mul_cancel, hθ_zero, eq_comm, add_eq_zero_iff_eq_neg] at hinv
              rw [hinv, h1]⟩ }
      have hle_S : permDerivedSubspace ↥P₀ Δ (m + 1) ≤ S_sub := by
        dsimp only [permDerivedSubspace]
        rw [AddSubgroup.closure_le]
        rintro _ ⟨p, hp, v, hv, rfl⟩
        obtain ⟨q, hq_mem, rfl⟩ := ihm hv
        have hc_QP : ⁅p, (q.1 : ↥P₀)⁆ ∈ Q_P := by
          rw [commutatorElement_def]
          exact Q_P.mul_mem (hQP_norm.conj_mem q.1 q.2 p) (Q_P.inv_mem q.2)
        have hc_D : ⁅p, (q.1 : ↥P₀)⁆ ∈ _root_.Subgroup.derivedSeries ↥P₀ (m + 1) := by
          rw [_root_.Subgroup.derivedSeries_succ]
          exact _root_.Subgroup.commutator_mem_commutator hp hq_mem
        refine ⟨⟨⁅p, (q.1 : ↥P₀)⁆, hc_QP⟩, hc_D, ?_⟩
        have hdecomp : (⟨⁅p, (q.1 : ↥P₀)⁆, hc_QP⟩ : ↥Q_P) = conjQP p q * q⁻¹ :=
          Subtype.ext (by simp [conjQP, commutatorElement_def, mul_assoc])
        have hq_inv : θ q⁻¹ = -θ q := by
          have hinv := hθ_mul q⁻¹ q
          rw [inv_mul_cancel, hθ_zero, eq_comm, add_eq_zero_iff_eq_neg] at hinv
          exact hinv
        rw [hdecomp, hθ_mul, hθ_conj, hq_inv, sub_eq_add_neg]
      intro v hv
      exact hle_S hv
  let δ₀ : Δ := ⟨idx0, MulAction.mem_orbit_self idx0⟩
  have hx₀_move : x₀ • δ₀ ≠ δ₀ := fun heq ↦ hi₀ (congrArg (fun x : Δ ↦ x.1.idx) heq)
  have hne_bot : permDerivedSubspace ↥P₀ Δ (d + 1) ≠ ⊥ :=
    permDerivedSubspace_ne_bot P.isPGroup hx₀ hx₀_move
  have hex_v : ∃ v ∈ permDerivedSubspace ↥P₀ Δ (d + 1), v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne_bot (eq_bot_iff.mpr fun v hv ↦ AddSubgroup.mem_bot.mpr (hall v hv))
  obtain ⟨v, hv, hv0⟩ := hex_v
  obtain ⟨q, hq_mem, rfl⟩ := hrealize (d + 1) hv
  have hP_nilp : _root_.Group.IsNilpotent ↥P₀ := P.isPGroup.isNilpotent
  have hP_bot : _root_.Subgroup.derivedSeries ↥P₀ (d + 1) = ⊥ :=
    _root_.Group.derivedLength_le_iff.mp (hd P)
  rw [hP_bot, _root_.Subgroup.mem_bot] at hq_mem
  have hq1 : q = 1 := Subtype.ext hq_mem
  exact hv0 (hq1 ▸ hθ_zero)

end SylowDerivedDrop

end PaperLib
