module

import PaperLib.Meta.Megatheorem
public import PaperLib.GroupTheory.FiniteSimpleGroup.ExpectedOrder
public import PaperLib.GroupTheory.FiniteSimpleGroup.ONanScott.Types
public import PaperLib.GroupTheory.FiniteSimpleGroup.PrimitiveWreath

import PaperLib.GroupTheory.FiniteSimpleGroup.DiagonalAction
import PaperLib.GroupTheory.FiniteSimpleGroup.OddOrderCorollaries.Basic
import PaperLib.GroupTheory.FiniteSimpleGroup.OddOrderCorollaries.SemisimpleSocle
import PaperLib.GroupTheory.FiniteSimpleGroup.ProductAction

/-!
# The O'Nan–Scott Theorem and the Burnside–Galois–CFSG Prime-Degree Dichotomy

This module re-exports `PaperLib.GroupTheory.FiniteSimpleGroup.ONanScott.Types` (affine general
linear groups, twisted wreath products, permutation equivalence, and the eight Liebeck–Praeger–Saxl
O'Nan–Scott structural types) and develops (under standard Lean axioms) abelian-socle and
prime-degree exclusions, the
canonical O'Nan–Scott megatheorem and `@[megatheorem_corollary]` Burnside–Galois–CFSG prime-degree
dichotomy, and (under standard Lean axioms) base-case witnesses ($\mathrm{HA}$, $\mathrm{AS}$) and
hypothesis-sharpness
counterexamples (dropping primitivity and dropping finiteness).

## Main declarations

- `glFinOneMulEquivUnits`, `not_prime_natCard_of_isNonabelianSimple`,
  `isCyclic_of_subgroup_gl_fin_one`, `natCard_dvd_of_subgroup_gl_fin_one`,
  `MulAction.not_isOfONanScottType_of_isMulCommutative_socle`,
  `MulAction.not_isOfONanScottType_of_prime_natCard`,
  `MulAction.exists_permActionEquiv_semidirect_fin_one_of_isHolomorphAffine`,
  `MulAction.exists_quotient_socle_mulEquiv_gl_fin_one`,
  `MulAction.isSolvable_of_isHolomorphAffine_of_prime_degree`: proved under standard Lean axioms,
  exclusions and helpers.
- `MulAction.existsUnique_isOfONanScottType`, `MulAction.oNanScottTheoremStatement`,
  `MulAction.exists_isOfONanScottType`, `MulAction.prime_degree_primitive_dichotomy`,
  `MulAction.isSolvable_iff_isHolomorphAffine_of_prime_degree`: O'Nan–Scott megatheorem and
  corollaries.
- `MulAction.existsUnique_isOfONanScottType_semidirectSubgroup_bot_zmod_three`,
  `MulAction.existsUnique_isOfONanScottType_alternatingGroup_fin_five`,
  `MulAction.not_exists_isOfONanScottType_multiplicative_zmod_four`,
  `MulAction.not_exists_isOfONanScottType_agl_rat`: proved under standard Lean axioms, base-case
  and sharpness witnesses.
-/

@[expose] public section

/-! ### 3. Under standard Lean axioms, prime-degree helpers and structural exclusion lemmas -/

section StandardAxiomsPrimeDegreeHelpers

/-- Canonical multiplicative isomorphism $\mathrm{GL}_1(R) \simeq^* R^\times$ over a commutative
ring $R$. -/
def glFinOneMulEquivUnits (R : Type*) [CommRing R] :
    LinearMap.GeneralLinearGroup R (Fin 1 → R) ≃* Rˣ :=
  Units.mapEquiv ((LinearEquiv.funUnique (Fin 1) R R).conjRingEquiv.toMulEquiv.trans
    { toFun := fun f ↦ f 1
      invFun := fun r ↦ LinearMap.mulLeft R r
      left_inv := fun f ↦ LinearMap.ext fun x ↦ by
        simpa only [LinearMap.mulLeft_apply, smul_eq_mul, mul_one, mul_comm] using
          (f.map_smul x 1).symm
      right_inv := fun r ↦ by simp only [LinearMap.mulLeft_apply, mul_one]
      map_mul' := fun f g ↦ by
        simpa only [mul_apply_eq_comp, smul_eq_mul, mul_one, one_mul, mul_comm] using
          f.map_smul (g 1) 1 })

/-- Evaluation of `glFinOneMulEquivUnits R A` in $R$ as the zeroth coordinate of $A \cdot 1$. -/
@[simp, grind =] lemma glFinOneMulEquivUnits_apply_val {R : Type*} [CommRing R]
    (A : LinearMap.GeneralLinearGroup R (Fin 1 → R)) :
    (glFinOneMulEquivUnits R A : R) = (A • (fun _ : Fin 1 ↦ (1 : R))) 0 := rfl

private lemma not_prime_pow_of_two_le {a m : ℕ} (ha : 2 ≤ a) (hm : 2 ≤ m) : ¬ (a ^ m).Prime := by
  intro hp
  have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
  have hdvd : a ∣ a ^ m := by rw [hm1, pow_succ']; exact dvd_mul_right a _
  rcases hp.eq_one_or_self_of_dvd a hdvd with rfl | hEq
  · omega
  · have hlt : a ^ 1 < a ^ m := Nat.pow_lt_pow_right (by omega) (by omega)
    rw [pow_one, ← hEq] at hlt
    exact lt_irrefl a hlt

/-- No nonabelian simple group has prime `Nat.card`. -/
theorem not_prime_natCard_of_isNonabelianSimple {T : Type*} [Group T]
    [hT : Group.IsNonabelianSimple T] : ¬ (Nat.card T).Prime := fun hp ↦ by
  have : Fact (Nat.card T).Prime := ⟨hp⟩
  have := isCyclic_of_prime_card (α := T) rfl
  exact hT.not_isMulCommutative IsCyclic.isMulCommutative

/-- Every subgroup $H \le \mathrm{GL}_1(\mathbb{F}_p)$ for prime $p$ is cyclic. -/
theorem isCyclic_of_subgroup_gl_fin_one {p : ℕ} (hp : p.Prime)
    (H : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) (Fin 1 → ZMod p))) : IsCyclic H := by
  have : Fact p.Prime := ⟨hp⟩
  exact (H.equivMapOfInjective (glFinOneMulEquivUnits (ZMod p)).toMonoidHom
    (glFinOneMulEquivUnits (ZMod p)).injective).isCyclic.mpr (Subgroup.isCyclic _)

/-- Every subgroup $H \le \mathrm{GL}_1(\mathbb{F}_p)$ for prime $p$ has order dividing $p - 1$. -/
theorem natCard_dvd_of_subgroup_gl_fin_one {p : ℕ} (hp : p.Prime)
    (H : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) (Fin 1 → ZMod p))) :
    Nat.card H ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.card_congr (H.equivMapOfInjective (glFinOneMulEquivUnits (ZMod p)).toMonoidHom
    (glFinOneMulEquivUnits (ZMod p)).injective).toEquiv, ← ZMod.card_units p,
    ← Nat.card_eq_fintype_card]
  exact Subgroup.card_subgroup_dvd_card _

private lemma not_isNonabelianSimple_of_mulEquiv_finPi_of_isMulCommutative {H T : Type*}
    [Group H] [Group T] [IsMulCommutative H] {k : ℕ} (hk : 1 ≤ k) (e : H ≃* (Fin k → T)) :
    ¬ Group.IsNonabelianSimple T := fun hT ↦ by
  have : NeZero k := ⟨by omega⟩
  exact hT.not_isMulCommutative <| .of_comm fun a b ↦ by
    have hEq := mul_comm' (e.symm fun _ ↦ a) (e.symm fun _ ↦ b)
    simpa only [map_mul, MulEquiv.apply_symm_apply, Pi.mul_apply] using congrFun (congrArg e hEq) 0

private lemma isMulCommutative_of_le_isMulCommutative {G : Type*} [Group G] {M S : Subgroup G}
    [IsMulCommutative S] (hle : M ≤ S) : IsMulCommutative M :=
  .of_comm fun a b ↦ by
    have hEq : (⟨a.1, hle a.2⟩ : S) * ⟨b.1, hle b.2⟩ = ⟨b.1, hle b.2⟩ * ⟨a.1, hle a.2⟩ :=
      mul_comm' _ _
    exact Subtype.ext (congrArg (Subtype.val : S → G) hEq)

namespace MulAction

/-- **Abelian-socle exclusion (under standard Lean axioms)**: whenever $\mathrm{Soc}(G)$ is
abelian, $(G, \Omega)$
cannot satisfy any of the seven non-affine O'Nan–Scott types. -/
theorem not_isOfONanScottType_of_isMulCommutative_socle {G Ω : Type*} [Group G] [MulAction G Ω]
    [hComm : IsMulCommutative (Subgroup.socle G)] {t : ONanScottType} (hHA : t ≠ .holomorphAffine) :
    ¬ IsOfONanScottType t G Ω := by
  cases t with
  | holomorphAffine => exact (hHA rfl).elim
  | almostSimple =>
    intro hAS
    have hSoc := (Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle.mp hAS.1).isNonabelianSimple
    exact hSoc.not_isMulCommutative hComm
  | simpleDiagonal =>
    rintro ⟨_, k, T, hk, hT, _, e, _⟩
    exact not_isNonabelianSimple_of_mulEquiv_finPi_of_isMulCommutative (by omega) e hT
  | compoundDiagonal =>
    rintro ⟨_, m, ℓ, _, T, _, _, hm, hℓ, _, hT, ⟨e⟩, _⟩
    exact not_isNonabelianSimple_of_mulEquiv_finPi_of_isMulCommutative
      (Nat.mul_pos (by omega) (by omega)) e hT
  | holomorphSimple =>
    rintro ⟨M, N, _, _, _, hM, _, _, _, _, hSoc, _⟩
    exact hM.not_isMulCommutative
      (isMulCommutative_of_le_isMulCommutative (hSoc.symm ▸ le_sup_left))
  | holomorphCompound =>
    rintro ⟨m, _, T, M, N, _, _, hm, _, hT, _, _, _, ⟨eM⟩, _, hSoc, _⟩
    have := isMulCommutative_of_le_isMulCommutative (hSoc.symm ▸ le_sup_left : M ≤ Subgroup.socle G)
    exact not_isNonabelianSimple_of_mulEquiv_finPi_of_isMulCommutative (by omega) eM hT
  | productAction =>
    rintro ⟨_, _, k, _, T, _, _, hk, _, hT, ⟨e⟩, _⟩
    exact not_isNonabelianSimple_of_mulEquiv_finPi_of_isMulCommutative (by omega) e hT
  | twistedWreath =>
    rintro ⟨_, _, k, T, _, _, hk, hT, ⟨e⟩, _⟩
    exact not_isNonabelianSimple_of_mulEquiv_finPi_of_isMulCommutative (by omega) e hT

/-- **Prime-degree exclusion (under standard Lean axioms)**: for finite $G$ acting on $\Omega$ of
prime cardinality
$p = |\Omega|$, $(G, \Omega)$ cannot satisfy any of the six O'Nan–Scott types outside
$\{\mathrm{HA}, \mathrm{AS}\}$. -/
theorem not_isOfONanScottType_of_prime_natCard {G Ω : Type*} [Group G] [Finite G] [MulAction G Ω]
    {p : ℕ} (hp : p.Prime) (hcard : Nat.card Ω = p) {t : ONanScottType}
    (hHA : t ≠ .holomorphAffine) (hAS : t ≠ .almostSimple) : ¬ IsOfONanScottType t G Ω := by
  cases t with
  | holomorphAffine => exact (hHA rfl).elim
  | almostSimple => exact (hAS rfl).elim
  | simpleDiagonal =>
    rintro ⟨_, k, T, hk, hT, hΩ, _⟩
    have h4 := Group.IsNonabelianSimple.four_le_natCard T
    rcases (by omega : k = 2 ∨ 3 ≤ k) with rfl | _
    · have h21 : 2 - 1 = 1 := rfl
      rw [h21, pow_one, hcard] at hΩ
      exact absurd (hΩ ▸ hp) (not_prime_natCard_of_isNonabelianSimple (T := T))
    · exact absurd (hΩ ▸ hcard ▸ hp) (not_prime_pow_of_two_le (by omega) (by omega))
  | compoundDiagonal =>
    rintro ⟨_, m, ℓ, _, T, _, _, hm, hℓ, _, hT, _, hΩ, _⟩
    have h4 := Group.IsNonabelianSimple.four_le_natCard T
    have hmℓ : 2 ≤ m * (ℓ - 1) := le_trans hm (Nat.le_mul_of_pos_right m (by omega))
    exact absurd (hΩ ▸ hcard ▸ hp) (not_prime_pow_of_two_le (by omega) hmℓ)
  | holomorphSimple =>
    rintro ⟨M, _, _, _, _, hM, _, _, _, hΩ, _⟩
    exact absurd (hΩ ▸ hcard ▸ hp) (not_prime_natCard_of_isNonabelianSimple (T := M))
  | holomorphCompound =>
    rintro ⟨m, _, T, _, _, _, _, hm, _, hT, _, _, _, _, _, _, _, _, hΩ, _⟩
    have h4 := Group.IsNonabelianSimple.four_le_natCard T
    exact absurd (hΩ ▸ hcard ▸ hp) (not_prime_pow_of_two_le (by omega) hm)
  | productAction =>
    rintro ⟨_, _, k, d, _, _, _, hk, hd, _, _, hΩ, _⟩
    exact absurd (hΩ ▸ hcard ▸ hp) (not_prime_pow_of_two_le hd hk)
  | twistedWreath =>
    rintro ⟨_, _, k, T, _, _, hk, hT, _, hΩ, _⟩
    have h4 := Group.IsNonabelianSimple.four_le_natCard T
    exact absurd (hΩ ▸ hcard ▸ hp) (not_prime_pow_of_two_le (by omega) hk)

/-- Every permutation group $(G, \Omega)$ of holomorph affine type $\mathrm{HA}$ of prime degree
$|\Omega| = p$ is permutationally equivalent to $\mathbb{F}_p \rtimes G_0 \le
\mathrm{AGL}_1(\mathbb{F}_p)$ for a subgroup $G_0 \le \mathrm{GL}_1(\mathbb{F}_p)$. -/
theorem exists_permActionEquiv_semidirect_fin_one_of_isHolomorphAffine {G Ω : Type*} [Group G]
    [MulAction G Ω] {p : ℕ} (hp : p.Prime) (hcard : Nat.card Ω = p)
    (hHA : IsHolomorphAffine G Ω) :
    ∃ G₀ : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) (Fin 1 → ZMod p)),
      IsPermActionEquiv G Ω (AffineGeneralLinearGroup.semidirectSubgroup G₀) (Fin 1 → ZMod p) := by
  obtain ⟨_, _, _, q, k, hq, _, hqk, _, G₀, _, hEqv⟩ := hHA
  have hk1 : k = 1 := by
    by_contra hne1
    exact not_prime_pow_of_two_le hq.two_le (by omega) (hqk ▸ hcard ▸ hp)
  cases hk1
  have hqp : p = q := by simpa only [pow_one, hcard] using hqk
  cases hqp
  exact ⟨G₀, hEqv⟩

/-- For a finite group action $(G, \Omega)$ of holomorph affine type $\mathrm{HA}$ of prime degree
$|\Omega| = p$, $G / \mathrm{Soc}(G)$ embeds isomorphically into $\mathrm{GL}_1(\mathbb{F}_p)$. -/
theorem exists_quotient_socle_mulEquiv_gl_fin_one {G Ω : Type*} [Group G] [Finite G]
    [MulAction G Ω] {p : ℕ} (hp : p.Prime) (hcard : Nat.card Ω = p)
    (hHA : IsHolomorphAffine G Ω) :
    ∃ R₀ : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) (Fin 1 → ZMod p)),
      Nonempty ((G ⧸ Subgroup.socle G) ≃* R₀) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨G₀, eG, _, _⟩ :=
    exists_permActionEquiv_semidirect_fin_one_of_isHolomorphAffine hp hcard hHA
  let π : G →* LinearMap.GeneralLinearGroup (ZMod p) (Fin 1 → ZMod p) :=
    (AffineGeneralLinearGroup.linearHom (ZMod p) (Fin 1 → ZMod p)).comp
      ((Subgroup.subtype _).comp eG.toMonoidHom)
  let eKer : π.ker ≃* Multiplicative (ZMod p) :=
    { toFun := fun g ↦ Multiplicative.ofAdd ((eG g).1.translation 0)
      invFun := fun z ↦ ⟨eG.symm ⟨⟨fun _ ↦ Multiplicative.toAdd z, 1⟩, one_mem G₀⟩, by
        simp only [π, MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          Subgroup.coe_subtype, AffineGeneralLinearGroup.linearHom_apply,
          MulEquiv.apply_symm_apply]⟩
      left_inv := fun g ↦ Subtype.ext (eG.injective (Subtype.ext (AffineGeneralLinearGroup.ext
        (funext fun i ↦ by rw [Subsingleton.elim i 0, MulEquiv.apply_symm_apply]; rfl)
        (by rw [MulEquiv.apply_symm_apply]; exact g.2.symm))))
      right_inv := fun z ↦ by simp only [MulEquiv.apply_symm_apply]; rfl
      map_mul' := fun g₁ g₂ ↦ by
        have h1 : (eG g₁.1).1.linear = 1 := g₁.2
        simp only [Subgroup.coe_mul, map_mul, AffineGeneralLinearGroup.mul_translation,
          h1, one_smul, Pi.add_apply, ofAdd_add] }
  have hKerCard : Nat.card π.ker = p := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card] using
      Nat.card_congr eKer.toEquiv
  have hKerNe : π.ker ≠ ⊥ := fun hb ↦ by
    have := hp.two_le; rw [hb, Subgroup.card_bot] at hKerCard; omega
  have hKerMin : PaperLib.Subgroup.IsMinimalNormal π.ker :=
    ⟨inferInstance, hKerNe, fun H _ hle ↦
      (hp.eq_one_or_self_of_dvd _ (hKerCard ▸ Subgroup.card_dvd_of_le hle)).elim
        (fun h1 ↦ Or.inl (Subgroup.card_eq_one.mp h1))
        (fun hcardH ↦ Or.inr (Subgroup.eq_of_le_of_card_ge hle (by omega)))⟩
  have hKerEq : π.ker = Subgroup.socle G :=
    (hHA.1.eq_bot_or_eq_self inferInstance
      (Subgroup.le_socle_of_isMinimalNormal hKerMin)).resolve_left hKerNe
  exact ⟨π.range, ⟨(QuotientGroup.quotientMulEquivOfEq hKerEq.symm).trans
    (QuotientGroup.quotientKerEquivRange π)⟩⟩

/-- Every finite permutation group $(G, \Omega)$ of holomorph affine type $\mathrm{HA}$ of prime
degree $|\Omega| = p$ is solvable. -/
theorem isSolvable_of_isHolomorphAffine_of_prime_degree {G Ω : Type*} [Group G] [Finite G]
    [MulAction G Ω] {p : ℕ} (hp : p.Prime) (hcard : Nat.card Ω = p)
    (hHA : IsHolomorphAffine G Ω) : Group.IsSolvable G := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨R₀, ⟨eQ⟩⟩ := exists_quotient_socle_mulEquiv_gl_fin_one hp hcard hHA
  let _ : CommGroup (Subgroup.socle G) :=
    @IsCyclic.commGroup _ _ (isCyclic_of_prime_card (hHA.2.2.1.natCard_eq.trans hcard))
  let _ : CommGroup (G ⧸ Subgroup.socle G) :=
    @IsCyclic.commGroup _ _ (eQ.isCyclic.mpr (isCyclic_of_subgroup_gl_fin_one hp R₀))
  exact Group.isSolvable_of_ker_le_range (Subgroup.socle G).subtype
    (QuotientGroup.mk' (Subgroup.socle G))
    (by rw [QuotientGroup.ker_mk', Subgroup.range_subtype])

end MulAction

end StandardAxiomsPrimeDegreeHelpers

/-! ### 3. Pure-proof under standard Lean axioms of the O'Nan–Scott theorem and prime-degree
dichotomy corollaries -/

namespace MulAction

section ONanScottTheorem

universe u v

private lemma not_isMinimalNormal_socle_of_two_minimalNormal {G : Type*} [Group G]
    {M N : Subgroup G} (hM : PaperLib.Subgroup.IsMinimalNormal M)
    (hN : PaperLib.Subgroup.IsMinimalNormal N) (hne : M ≠ N) :
    ¬ PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G) := fun hSoc ↦ by
  have hM_eq : M = Subgroup.socle G :=
    (hSoc.eq_bot_or_eq_self hM.normal (Subgroup.le_socle_of_isMinimalNormal hM)).resolve_left
      hM.ne_bot
  have hN_eq : N = Subgroup.socle G :=
    (hSoc.eq_bot_or_eq_self hN.normal (Subgroup.le_socle_of_isMinimalNormal hN)).resolve_left
      hN.ne_bot
  exact hne (hM_eq.trans hN_eq.symm)

private def finOneMulEquiv (A : Type*) [Group A] : A ≃* (Fin 1 → A) where
  toFun a _ := a
  invFun f := f 0
  left_inv _ := rfl
  right_inv f := funext fun i ↦ by rw [Subsingleton.elim i 0]
  map_mul' _ _ := rfl

private lemma isNonabelianSimple_of_mulEquiv_oNan {A B : Type*} [Group A] [Group B]
    [hA : Group.IsNonabelianSimple A] (e : A ≃* B) : Group.IsNonabelianSimple B :=
  have : IsSimpleGroup B := e.symm.isSimpleGroup
  ⟨fun hComm ↦ hA.not_isMulCommutative
    (.of_comm fun x y ↦ e.injective (by rw [map_mul, map_mul, mul_comm']))⟩

private lemma not_almostSimple_of_socle_finPi {G Ω : Type*} [Group G] [MulAction G Ω] {k : ℕ}
    {T : Subgroup G} (hk : 2 ≤ k) [Group.IsNonabelianSimple T]
    (e : Subgroup.socle G ≃* (Fin k → T)) (hAS : IsAlmostSimplePrimitive G Ω) : False := by
  have hSocNA := (Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle.mp hAS.1).isNonabelianSimple
  have hk1 := MulEquiv.eq_of_finPi_mulEquiv_finPi
    ((finOneMulEquiv (Subgroup.socle G)).symm.trans e)
  omega

private lemma pow_exp_eq_of_finPi_socle {G Ω : Type*} [Group G] [Finite G]
    {r₁ r₂ a₁ a₂ : ℕ} {T₁ T₂ : Subgroup G} [Group.IsNonabelianSimple T₁]
    [Group.IsNonabelianSimple T₂] (hr₁ : 1 ≤ r₁)
    (e₁ : Subgroup.socle G ≃* (Fin r₁ → T₁)) (e₂ : Subgroup.socle G ≃* (Fin r₂ → T₂))
    (hΩ₁ : Nat.card Ω = Nat.card T₁ ^ a₁) (hΩ₂ : Nat.card Ω = Nat.card T₂ ^ a₂) :
    r₁ = r₂ ∧ a₁ = a₂ := by
  have hr : r₁ = r₂ := MulEquiv.eq_of_finPi_mulEquiv_finPi (e₁.symm.trans e₂)
  obtain ⟨eT⟩ := MulEquiv.nonempty_mulEquiv_of_finPi_mulEquiv_finPi (by omega : 0 < r₁)
    (e₁.symm.trans e₂)
  have hcardT : Nat.card T₁ = Nat.card T₂ := Nat.card_congr eT.toEquiv
  have h4 := Group.IsNonabelianSimple.four_le_natCard T₁
  have hpow : Nat.card T₁ ^ a₁ = Nat.card T₁ ^ a₂ := by rw [← hΩ₁, hΩ₂, ← hcardT]
  exact ⟨hr, Nat.pow_right_injective (by omega : 1 < Nat.card T₁) hpow⟩

private lemma isMinimalNormal_socle_of_type {G Ω : Type*} [Group G] [MulAction G Ω]
    {t : ONanScottType} (ht : IsOfONanScottType t G Ω)
    (hnot : t ≠ .holomorphSimple ∧ t ≠ .holomorphCompound) :
    PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G) := by
  cases t with
  | holomorphAffine => exact ht.1
  | almostSimple =>
    have : Group.IsAlmostSimple G := ht.1
    exact Subgroup.isMinimalNormal_socle_of_isAlmostSimple
  | simpleDiagonal | compoundDiagonal | productAction | twistedWreath => exact ht.1
  | holomorphSimple => exact (hnot.1 rfl).elim
  | holomorphCompound => exact (hnot.2 rfl).elim

private lemma not_isMinimalNormal_socle_of_two_type {G Ω : Type*} [Group G] [MulAction G Ω]
    {t : ONanScottType} (ht : IsOfONanScottType t G Ω)
    (htwo : t = .holomorphSimple ∨ t = .holomorphCompound) :
    ¬ PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G) := by
  rcases htwo with rfl | rfl
  · obtain ⟨M, N, hM, hN, hne, _⟩ := ht
    exact not_isMinimalNormal_socle_of_two_minimalNormal hM hN hne
  · obtain ⟨_, _, _, M, N, _, _, _, _, _, hM, hN, hne, _⟩ := ht
    exact not_isMinimalNormal_socle_of_two_minimalNormal hM hN hne

private lemma not_holomorphSimple_and_holomorphCompound {G Ω : Type*} [Group G] [Finite G]
    [MulAction G Ω] [FaithfulSMul G Ω] [Nontrivial Ω] [IsPreprimitive G Ω]
    (hHS : IsOfONanScottType .holomorphSimple G Ω)
    (hHC : IsOfONanScottType .holomorphCompound G Ω) : False := by
  obtain ⟨M₁, N₁, hM₁, hN₁, hne₁, hM₁_na, ⟨eMN⟩, _⟩ := hHS
  obtain ⟨m, _, T, M₂, _, _, _, hm, _, hT, hM₂, _, _, ⟨eM₂⟩, _⟩ := hHC
  have hN₁_na : Group.IsNonabelianSimple N₁ := isNonabelianSimple_of_mulEquiv_oNan eMN
  rcases eq_or_eq_of_isMinimalNormal (Ω := Ω) hM₁ hN₁ hne₁ hM₂ with rfl | rfl
  · have := MulEquiv.eq_of_finPi_mulEquiv_finPi ((finOneMulEquiv M₂).symm.trans eM₂); omega
  · have := MulEquiv.eq_of_finPi_mulEquiv_finPi ((finOneMulEquiv M₂).symm.trans eM₂); omega

private lemma not_productAction_and_simpleDiagonal {G Ω : Type*} [Group G] [Finite G]
    [MulAction G Ω] [FaithfulSMul G Ω] [Nontrivial Ω] [IsPreprimitive G Ω]
    (hPA : IsOfONanScottType .productAction G Ω)
    (hSD : IsOfONanScottType .simpleDiagonal G Ω) : False := by
  obtain ⟨_, hNotReg, _, _, T₁, _, _, _, _, hT₁, ⟨eSoc₁⟩, _, _, _, ⟨eSocH₁⟩,
    eG₁, eΩ₁, hinter₁, hbase₁⟩ := hPA
  obtain ⟨ω, L, x, hL, hxL, hxStab, hx1⟩ :=
    exists_ne_one_mem_minimalNormal_of_wreath_nonregular hNotReg eG₁ eΩ₁ hinter₁ hbase₁
      eSoc₁ eSocH₁
  obtain ⟨_, k₂, T₂, hk₂, hT₂, _, e₂, _, _, _, hdiag⟩ := hSD
  obtain ⟨α, hα⟩ := hdiag ω
  exact hx1 (eq_one_of_mem_minimalNormal_of_fullDiagonal hk₂ e₂ ω α hα hL hxL hxStab)

private lemma not_productAction_and_compoundDiagonal {G Ω : Type*} [Group G] [Finite G]
    [MulAction G Ω] [FaithfulSMul G Ω] [Nontrivial Ω] [IsPreprimitive G Ω]
    (hPA : IsOfONanScottType .productAction G Ω)
    (hCD : IsOfONanScottType .compoundDiagonal G Ω) : False := by
  obtain ⟨_, hNotReg, _, _, T₁, _, _, _, _, hT₁, ⟨eSoc₁⟩, _, _, _, ⟨eSocH₁⟩,
    eG₁, eΩ₁, hinter₁, hbase₁⟩ := hPA
  obtain ⟨ω, L, x, hL, hxL, hxStab, hx1⟩ :=
    exists_ne_one_mem_minimalNormal_of_wreath_nonregular hNotReg eG₁ eΩ₁ hinter₁ hbase₁
      eSoc₁ eSocH₁
  obtain ⟨_, m, ℓ, _, T, H, _, _, hℓ, _, hT, ⟨eSocG⟩, _, _, hHSD, ⟨eSocH⟩,
    eG, eΩ, hinter, hbase⟩ := hCD
  obtain ⟨_, k_H, T_H, _, hT_H, _, e_H, _, _, _, hHdiag⟩ := hHSD
  have hℓ_eq : ℓ = k_H := MulEquiv.eq_of_finPi_mulEquiv_finPi (eSocH.symm.trans e_H)
  subst hℓ_eq
  obtain ⟨eT⟩ := MulEquiv.nonempty_mulEquiv_of_finPi_mulEquiv_finPi (by omega : 0 < ℓ)
    (eSocH.symm.trans e_H)
  let eSocG' : Subgroup.socle G ≃* (Fin (m * ℓ) → T_H) :=
    eSocG.trans (MulEquiv.piCongrRight fun _ ↦ eT)
  exact hx1 (eq_one_of_mem_minimalNormal_of_wreath_fullDiagonal hℓ eG eΩ hinter hbase
    eSocG' e_H hHdiag ω hL hxL hxStab)

private lemma not_twistedWreath_and_simpleDiagonal {G Ω : Type*} [Group G] [Finite G]
    [MulAction G Ω] (hTW : IsOfONanScottType .twistedWreath G Ω)
    (hSD : IsOfONanScottType .simpleDiagonal G Ω) : False := by
  obtain ⟨_, _, k₁, T₁, _, _, hk₁, hT₁, ⟨e₁⟩, hΩ₁, _⟩ := hTW
  obtain ⟨_, k₂, T₂, _, hT₂, hΩ₂, e₂, _⟩ := hSD
  have ⟨hk, hexp⟩ := pow_exp_eq_of_finPi_socle (by omega) e₁ e₂ hΩ₁ hΩ₂
  omega

private lemma not_twistedWreath_and_compoundDiagonal {G Ω : Type*} [Group G] [Finite G]
    [MulAction G Ω] (hTW : IsOfONanScottType .twistedWreath G Ω)
    (hCD : IsOfONanScottType .compoundDiagonal G Ω) : False := by
  obtain ⟨_, _, k, T₁, _, _, hk, hT₁, ⟨e₁⟩, hΩ₁, _⟩ := hTW
  obtain ⟨_, m, ℓ, _, T₂, _, _, hm, hℓ, _, hT₂, ⟨e₂⟩, hΩ₂, _⟩ := hCD
  have ⟨hk_eq, hexp⟩ := pow_exp_eq_of_finPi_socle (by omega) e₁ e₂ hΩ₁ hΩ₂
  have hmul : m * ℓ = m * (ℓ - 1) := hk_eq.symm.trans hexp
  have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) hmul
  omega

private lemma not_simpleDiagonal_and_compoundDiagonal {G Ω : Type*} [Group G] [Finite G]
    [MulAction G Ω] (hSD : IsOfONanScottType .simpleDiagonal G Ω)
    (hCD : IsOfONanScottType .compoundDiagonal G Ω) : False := by
  obtain ⟨_, k, T₁, hk, hT₁, hΩ₁, e₁, _⟩ := hSD
  obtain ⟨_, m, ℓ, _, T₂, _, _, hm, hℓ, _, hT₂, ⟨e₂⟩, hΩ₂, _⟩ := hCD
  have ⟨hk_eq, hexp⟩ := pow_exp_eq_of_finPi_socle (by omega) e₁ e₂ hΩ₁ hΩ₂
  have h1 : m * ℓ = m * (ℓ - 1) + m := by
    calc m * ℓ = m * ((ℓ - 1) + 1) := by rw [Nat.sub_add_cancel (by omega)]
      _ = m * (ℓ - 1) + m := by rw [mul_add, mul_one]
  omega

private lemma eq_of_isOfONanScottType {G : Type u} {Ω : Type v} [Group G] [Finite G]
    [MulAction G Ω] [FaithfulSMul G Ω] [Nontrivial Ω] [IsPreprimitive G Ω]
    {t₁ t₂ : ONanScottType} (h₁ : IsOfONanScottType t₁ G Ω) (h₂ : IsOfONanScottType t₂ G Ω) :
    t₁ = t₂ := by
  by_contra hne
  by_cases hHA₁ : t₁ = .holomorphAffine
  · subst hHA₁
    have : IsMulCommutative (Subgroup.socle G) := h₁.2.1
    exact not_isOfONanScottType_of_isMulCommutative_socle (Ne.symm hne) h₂
  by_cases hHA₂ : t₂ = .holomorphAffine
  · subst hHA₂
    have : IsMulCommutative (Subgroup.socle G) := h₂.2.1
    exact not_isOfONanScottType_of_isMulCommutative_socle hne h₁
  by_cases hTwo₁ : t₁ = .holomorphSimple ∨ t₁ = .holomorphCompound
  · by_cases hTwo₂ : t₂ = .holomorphSimple ∨ t₂ = .holomorphCompound
    · rcases hTwo₁ with rfl | rfl <;> rcases hTwo₂ with rfl | rfl
      · exact hne rfl
      · exact not_holomorphSimple_and_holomorphCompound h₁ h₂
      · exact not_holomorphSimple_and_holomorphCompound h₂ h₁
      · exact hne rfl
    · push Not at hTwo₂
      exact not_isMinimalNormal_socle_of_two_type h₁ hTwo₁
        (isMinimalNormal_socle_of_type h₂ hTwo₂)
  by_cases hTwo₂ : t₂ = .holomorphSimple ∨ t₂ = .holomorphCompound
  · push Not at hTwo₁
    exact not_isMinimalNormal_socle_of_two_type h₂ hTwo₂
      (isMinimalNormal_socle_of_type h₁ hTwo₁)
  cases t₁ <;> cases t₂
  all_goals try exact hne rfl
  all_goals try exact (hHA₁ rfl).elim
  all_goals try exact (hHA₂ rfl).elim
  all_goals try exact (hTwo₁ (Or.inl rfl)).elim
  all_goals try exact (hTwo₁ (Or.inr rfl)).elim
  all_goals try exact (hTwo₂ (Or.inl rfl)).elim
  all_goals try exact (hTwo₂ (Or.inr rfl)).elim
  · obtain ⟨_, k, T, hk, hT, _, e, _⟩ := h₂
    exact not_almostSimple_of_socle_finPi hk e h₁
  · obtain ⟨_, m, ℓ, _, T, _, _, hm, hℓ, _, hT, ⟨e⟩, _⟩ := h₂
    exact not_almostSimple_of_socle_finPi
      (le_trans hm (Nat.le_mul_of_pos_right m (by omega))) e h₁
  · obtain ⟨_, _, k, _, T, _, _, hk, _, hT, ⟨e⟩, _⟩ := h₂
    exact not_almostSimple_of_socle_finPi hk e h₁
  · obtain ⟨_, _, k, T, _, _, hk, hT, ⟨e⟩, _⟩ := h₂
    exact not_almostSimple_of_socle_finPi hk e h₁
  · obtain ⟨_, k, T, hk, hT, _, e, _⟩ := h₁
    exact not_almostSimple_of_socle_finPi hk e h₂
  · exact not_simpleDiagonal_and_compoundDiagonal h₁ h₂
  · exact not_productAction_and_simpleDiagonal h₂ h₁
  · exact not_twistedWreath_and_simpleDiagonal h₂ h₁
  · obtain ⟨_, m, ℓ, _, T, _, _, hm, hℓ, _, hT, ⟨e⟩, _⟩ := h₁
    exact not_almostSimple_of_socle_finPi
      (le_trans hm (Nat.le_mul_of_pos_right m (by omega))) e h₂
  · exact not_simpleDiagonal_and_compoundDiagonal h₂ h₁
  · exact not_productAction_and_compoundDiagonal h₂ h₁
  · exact not_twistedWreath_and_compoundDiagonal h₂ h₁
  · obtain ⟨_, _, k, _, T, _, _, hk, _, hT, ⟨e⟩, _⟩ := h₁
    exact not_almostSimple_of_socle_finPi hk e h₂
  · exact not_productAction_and_simpleDiagonal h₁ h₂
  · exact not_productAction_and_compoundDiagonal h₁ h₂
  · exact h₁.2.1 h₂.2.1
  · obtain ⟨_, _, k, T, _, _, hk, hT, ⟨e⟩, _⟩ := h₁
    exact not_almostSimple_of_socle_finPi hk e h₂
  · exact not_twistedWreath_and_simpleDiagonal h₁ h₂
  · exact not_twistedWreath_and_compoundDiagonal h₁ h₂
  · exact h₂.2.1 h₁.2.1

private lemma exists_isOfONanScottType_aux {G : Type u} {Ω : Type v} [Group G] [Finite G]
    [MulAction G Ω] [FaithfulSMul G Ω] [Nontrivial Ω] [IsPreprimitive G Ω] :
    ∃ t : ONanScottType, IsOfONanScottType t G Ω := by
  rcases quasiprimitive_socle_dichotomy (G := G) (Ω := Ω) with ⟨hAff, _⟩ | ⟨hSem, _⟩
  · obtain ⟨hSocMin, _, hReg, p, k, hp, hk, ⟨eSoc⟩, _, hcardΩ⟩ := hAff
    have hComm : IsMulCommutative (Subgroup.socle G) :=
      .of_comm fun a b ↦ eSoc.injective (by rw [map_mul, map_mul, mul_comm])
    obtain ⟨G₀, eG, eΩ, hIrr, hinter⟩ :=
      exists_agl_semidirect_of_elementaryAbelian_socle hSocMin hReg hp hk eSoc
    exact ⟨.holomorphAffine, hSocMin, hComm, hReg, p, k, hp, hk, hcardΩ, ⟨eSoc⟩,
      G₀, hIrr, eG, eΩ, hinter⟩
  · obtain ⟨_, _, hCenter, _, _⟩ := hSem
    obtain ⟨M, hM, _⟩ := Subgroup.exists_isMinimalNormal_le_of_normal_of_ne_bot
      (socle_ne_bot_of_isQuasiPreprimitive (G := G) Ω)
    have hMnotComm : ¬ IsMulCommutative M := fun hComm ↦ by
      have huniq : ∀ N : Subgroup G, PaperLib.Subgroup.IsMinimalNormal N → N = M := fun N hN ↦ by
        by_contra hne
        exact not_isMulCommutative_of_isMinimalNormal_of_ne Ω hM hN (Ne.symm hne) hComm
      have hSocM : Subgroup.socle G = M := le_antisymm
        (Subgroup.socle_le_iff.mpr fun N hN ↦ (huniq N hN).le)
        (Subgroup.le_socle_of_isMinimalNormal hM)
      obtain ⟨⟨x, hx⟩, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hM.ne_bot
      have hxC : (⟨x, hSocM.symm ▸ hx⟩ : Subgroup.socle G) ∈ Subgroup.center (Subgroup.socle G) :=
        Subgroup.mem_center_iff.mpr fun y ↦ Subtype.ext <|
          congrArg (Subtype.val : M → G) (mul_comm' (⟨y.1, hSocM ▸ y.2⟩ : M) ⟨x, hx⟩)
      rw [hCenter, Subgroup.mem_bot] at hxC
      exact hx1 (Subtype.ext (congrArg (Subtype.val : Subgroup.socle G → G) hxC))
    obtain ⟨m, T, hm1, hT, ⟨eM⟩⟩ :=
      Subgroup.exists_isNonabelianSimple_finPi_of_isMinimalNormal hM hMnotComm
    by_cases hTwo : ∃ N : Subgroup G, PaperLib.Subgroup.IsMinimalNormal N ∧ N ≠ M
    · obtain ⟨N, hN, hNM⟩ := hTwo
      have hMN : M ≠ N := Ne.symm hNM
      obtain ⟨ω₀⟩ : Nonempty Ω := inferInstance
      rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2
      · let eMT : M ≃* T := eM.trans (finOneMulEquiv T).symm
        have : IsSimpleGroup M := eMT.isSimpleGroup
        have hMna : Group.IsNonabelianSimple M := ⟨hMnotComm⟩
        exact ⟨.holomorphSimple, M, N, hM, hN, hMN, hMna, ⟨minNormalMulEquiv hM hN hMN ω₀⟩,
          isRegular_of_isMinimalNormal_of_ne (Ω := Ω) hM hN hMN,
          isRegular_of_isMinimalNormal_of_ne (Ω := Ω) hN hM hMN.symm,
          (natCard_eq_of_isMinimalNormal_of_ne (Ω := Ω) hM hN hMN).symm,
          socle_eq_sup_of_isMinimalNormal_of_ne Ω hM hN hMN,
          exists_inj_outAut_of_two_minimalNormal (Ω := Ω) hM hN hMN⟩
      · obtain ⟨d, H, G', eG, eΩ, M_H, N_H, hd2, hd_eq, hHprim, hinter, hMH_min, hNH_min,
          hMH_ne, hMH_na, hMN_eq, hRegMH, hRegNH, hcardMH, hSocH, hOutH⟩ :=
          exists_holomorphCompound_wreath (Ω := Ω) hm2 hM hN hMN eM
        have hcardΩ : Nat.card Ω = Nat.card T ^ m := by
          rw [Nat.card_congr eΩ, Nat.card_fun, Nat.card_fin, Nat.card_fin, hd_eq]
        exact ⟨.holomorphCompound, m, d, T, M, N, H, G', hm2, hd2, hT, hM, hN, hMN, ⟨eM⟩,
          ⟨(minNormalMulEquiv hM hN hMN ω₀).symm.trans eM⟩,
          socle_eq_sup_of_isMinimalNormal_of_ne Ω hM hN hMN,
          isRegular_of_isMinimalNormal_of_ne (Ω := Ω) hM hN hMN,
          isRegular_of_isMinimalNormal_of_ne (Ω := Ω) hN hM hMN.symm,
          hcardΩ, hHprim,
          ⟨M_H, N_H, hMH_min, hNH_min, hMH_ne, hMH_na, hMN_eq, hRegMH, hRegNH,
            hcardMH, hSocH, hOutH⟩,
          hd_eq, eG, eΩ, hinter⟩
    · have huniq : ∀ N : Subgroup G, PaperLib.Subgroup.IsMinimalNormal N → N = M := fun N hN ↦ by
        by_contra hne; exact hTwo ⟨N, hN, hne⟩
      have hSocEq : Subgroup.socle G = M := le_antisymm
        (Subgroup.socle_le_iff.mpr fun N hN ↦ (huniq N hN).le)
        (Subgroup.le_socle_of_isMinimalNormal hM)
      have hSocMin : PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G) := hSocEq ▸ hM
      let e : Subgroup.socle G ≃* (Fin m → T) := (MulEquiv.subgroupCongr hSocEq).trans eM
      have hSocTr : IsPretransitive (Subgroup.socle G) Ω :=
        ((isQuasiPreprimitive_iff_nontrivial_and_forall_normal_ne_bot G Ω).mp inferInstance).2
          (Subgroup.socle G) inferInstance (socle_ne_bot_of_isQuasiPreprimitive Ω)
      rcases (by omega : m = 1 ∨ 2 ≤ m) with rfl | hm2
      · let eMT : M ≃* T := eM.trans (finOneMulEquiv T).symm
        have : IsSimpleGroup M := eMT.isSimpleGroup
        have : Group.IsNonabelianSimple M := ⟨hMnotComm⟩
        have hAS : Group.IsAlmostSimple G :=
          isAlmostSimple_of_isQuasiPreprimitive_of_unique_isMinimalNormal Ω hM huniq
        refine ⟨.almostSimple, hAS, inferInstance, fun ω ↦
          ⟨IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive G ω, fun hle ↦ ?_⟩⟩
        obtain ⟨ω', hne'⟩ := exists_ne ω
        obtain ⟨b, hb⟩ := @exists_smul_eq _ _ _ hSocTr ω ω'
        exact hne' (hb.symm.trans (hle b.2))
      · obtain ⟨ω₀⟩ : Nonempty Ω := inferInstance
        let D : Subgroup (Fin m → T) :=
          ((Subgroup.socle G ⊓ stabilizer G ω₀).subgroupOf (Subgroup.socle G)).map e.toMonoidHom
        let R : Fin m → Subgroup T := fun i ↦ D.map (Pi.evalMonoidHom (fun _ : Fin m ↦ T) i)
        have hD_iff : ∀ b : Subgroup.socle G, b.1 ∈ stabilizer G ω₀ ↔ e b ∈ D := fun b ↦
          ⟨fun hb ↦ ⟨b, ⟨b.2, hb⟩, rfl⟩,
            fun ⟨b', hb', hEq⟩ ↦ (e.injective hEq) ▸ hb'.2⟩
        have htr_stab : ∀ i j : Fin m,
            ∃ p ∈ stabilizer G ω₀, Subgroup.coordPermHom e p i = j := fun i j ↦ by
          obtain ⟨⟨σ, g, hg⟩, hσ⟩ :=
            @exists_smul_eq _ _ _ (Subgroup.isPretransitive_coordPermHom_range e hSocMin) i j
          obtain ⟨b, hb⟩ := @exists_smul_eq _ _ _ hSocTr (g • ω₀) ω₀
          change b.1 • (g • ω₀) = ω₀ at hb
          refine ⟨b.1 * g, by simpa [mem_stabilizer_iff, mul_smul] using hb, ?_⟩
          rw [map_mul, Subgroup.coordPermHom_eq_one_of_mem e b.2, one_mul]
          simpa [← hg] using hσ
        have hR_conj : ∀ p ∈ stabilizer G ω₀, ∀ (i : Fin m) (t : T),
            t ∈ R i → Subgroup.coordConjAut e p i t ∈ R (Subgroup.coordPermHom e p i) := by
          rintro p hp i _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩
          let b' : Subgroup.socle G :=
            ⟨p * b.1 * p⁻¹, Subgroup.instNormalSocle.conj_mem b.1 b.2 p⟩
          have hb' : b'.1 ∈ stabilizer G ω₀ :=
            (stabilizer G ω₀).mul_mem ((stabilizer G ω₀).mul_mem hp hb.2)
              ((stabilizer G ω₀).inv_mem hp)
          exact ⟨e b', ⟨b', ⟨b'.2, hb'⟩, rfl⟩, Subgroup.coordPermHom_conj_apply e p b i⟩
        by_cases hR0_bot : R ⟨0, by omega⟩ = ⊥
        · have hR_bot : ∀ i : Fin m, R i = ⊥ := fun i ↦ eq_bot_iff.mpr fun t ht ↦ by
            obtain ⟨p, hp, hpi⟩ := htr_stab i ⟨0, by omega⟩
            have h1 : Subgroup.coordConjAut e p i t ∈ R ⟨0, by omega⟩ :=
              hpi ▸ hR_conj p hp i t ht
            rw [hR0_bot, Subgroup.mem_bot] at h1
            exact Subgroup.mem_bot.mpr ((Subgroup.coordConjAut e p i).injective
              (by simpa [map_one] using h1))
          have hReg : IsRegular (Subgroup.socle G) Ω := by
            refine ⟨⟨ω₀⟩, hSocTr,
              (isSemiregular_iff_eq_one_of_smul_eq (Subgroup.socle G) Ω).mpr fun b ω hfix ↦ ?_⟩
            obtain ⟨c, rfl⟩ := @exists_smul_eq _ _ _ hSocTr ω₀ ω
            let b' : Subgroup.socle G := c⁻¹ * b * c
            have hb' : b'.1 ∈ stabilizer G ω₀ := by
              rw [mem_stabilizer_iff]
              change (c.1⁻¹ * b.1 * c.1) • ω₀ = ω₀
              rw [mul_smul, mul_smul, inv_smul_eq_iff]
              exact hfix
            have hb'1 : b' = 1 := e.injective <| funext fun i ↦ by
              have hmem : e b' i ∈ R i := ⟨e b', (hD_iff b').mp hb', rfl⟩
              rw [hR_bot i, Subgroup.mem_bot] at hmem
              simpa [map_one] using hmem
            have hval : c⁻¹ * b * c = 1 := hb'1
            calc b = c * (c⁻¹ * b * c) * c⁻¹ := by group
              _ = 1 := by rw [hval]; group
          have hcardΩ : Nat.card Ω = Nat.card T ^ m := by
            rw [← hReg.natCard_eq, Nat.card_congr e.toEquiv, Nat.card_fun, Nat.card_fin]
          obtain ⟨P, act, hact_tr, i₀, Q, φ, eG, eΩ, hQ_iff, hinter⟩ :=
            exists_twistedWreath_equiv_of_regular_finPi_socle hSocMin hReg hm2 T e
          exact ⟨.twistedWreath, hSocMin, hReg, m, T, P, act, hm2, hT, ⟨e⟩, hcardΩ,
            hact_tr, i₀, Q, φ, hQ_iff, eG, eΩ, hinter⟩
        · by_cases hR0_top : R ⟨0, by omega⟩ = ⊤
          · have hsurj : ∀ i : Fin m, Function.Surjective (fun d : D ↦ d.1 i) := fun i t ↦ by
              obtain ⟨p, hp, hpi⟩ := htr_stab ⟨0, by omega⟩ i
              let t' : T := (Subgroup.coordConjAut e p ⟨0, by omega⟩).symm t
              have ht' : t' ∈ R ⟨0, by omega⟩ := hR0_top.symm ▸ Subgroup.mem_top t'
              have hmem : t ∈ R i := by
                have h := hR_conj p hp ⟨0, by omega⟩ t' ht'
                rw [hpi] at h
                simpa [t'] using h
              obtain ⟨f, hfD, hfi⟩ := hmem
              exact ⟨⟨f, hfD⟩, hfi⟩
            obtain ⟨r, α, _, hD_diag⟩ := Subgroup.exists_setoid_diagonal_of_surjective_eval D hsurj
            have hStab_diag : ∀ b : Subgroup.socle G, b.1 ∈ stabilizer G ω₀ ↔
                ∀ i j : Fin m, r.r i j → (α i).symm (e b i) = (α j).symm (e b j) :=
              fun b ↦ (hD_iff b).trans (hD_diag (e b))
            have hr_char : ∀ i j : Fin m, r.r i j ↔ ∀ d ∈ D, d i = 1 → d j = 1 := fun i j ↦ by
              classical
              constructor
              · intro hij d hd hdi
                have h := (hD_diag d).mp hd i j hij
                rw [hdi, map_one] at h
                exact (α j).symm.injective (by simpa [map_one] using h.symm)
              · intro hall
                by_contra hnot
                have : Nontrivial T := inferInstance
                obtain ⟨t₀, ht₀⟩ := exists_ne (1 : T)
                let f : Fin m → T := fun k ↦ if r.r k j then α k t₀ else 1
                have hfD : f ∈ D := (hD_diag f).mpr fun a b hab ↦ by
                  have hiff : r.r a j ↔ r.r b j :=
                    ⟨fun h ↦ r.iseqv.trans (r.iseqv.symm hab) h, fun h ↦ r.iseqv.trans hab h⟩
                  by_cases haj : r.r a j
                  · simp [f, haj, hiff.mp haj]
                  · simp [f, haj, mt hiff.mpr haj]
                have hfi : f i = 1 := by simp [f, hnot]
                have hfj := hall f hfD hfi
                have hjj : r.r j j := r.iseqv.refl j
                simp only [f, hjj, ite_true] at hfj
                exact ht₀ ((α j).injective (by simpa [map_one] using hfj))
            have hinv : ∀ (g : G) (i j : Fin m),
                r.r (Subgroup.coordPermHom e g i) (Subgroup.coordPermHom e g j) ↔ r.r i j := by
              intro g i j
              obtain ⟨c, hc⟩ := @exists_smul_eq _ _ _ hSocTr (g • ω₀) ω₀
              change c.1 • (g • ω₀) = ω₀ at hc
              let p : G := c.1 * g
              have hp : p ∈ stabilizer G ω₀ := by
                simpa [p, mem_stabilizer_iff, mul_smul] using hc
              have hpg : Subgroup.coordPermHom e p = Subgroup.coordPermHom e g := by
                simp [p, map_mul, Subgroup.coordPermHom_eq_one_of_mem e c.2]
              rw [← hpg, hr_char, hr_char]
              have hD_conj : ∀ (q : G) (_ : q ∈ stabilizer G ω₀) (d : Fin m → T),
                  d ∈ D → Subgroup.conjFinPiHom e q d ∈ D := fun q hq d hd ↦ by
                obtain ⟨b, hb, rfl⟩ := hd
                let b' : Subgroup.socle G :=
                  ⟨q * b.1 * q⁻¹, Subgroup.instNormalSocle.conj_mem b.1 b.2 q⟩
                have hb' : b'.1 ∈ stabilizer G ω₀ :=
                  (stabilizer G ω₀).mul_mem ((stabilizer G ω₀).mul_mem hq hb.2)
                    ((stabilizer G ω₀).inv_mem hq)
                exact ⟨b', ⟨b'.2, hb'⟩, (Subgroup.conjFinPiHom_apply e q b).symm⟩
              constructor
              · intro h d hd hdi
                have h1 := h (Subgroup.conjFinPiHom e p d) (hD_conj p hp d hd) <| by
                  obtain ⟨b, _, rfl⟩ := hd
                  rw [MulEquiv.coe_toMonoidHom] at hdi ⊢
                  rw [Subgroup.conjFinPiHom_apply, Subgroup.coordPermHom_conj_apply, hdi, map_one]
                obtain ⟨b, _, rfl⟩ := hd
                rw [MulEquiv.coe_toMonoidHom, Subgroup.conjFinPiHom_apply,
                  Subgroup.coordPermHom_conj_apply] at h1
                exact (Subgroup.coordConjAut e p j).injective (by simpa [map_one] using h1)
              · intro h d hd hdi
                have hpinv : p⁻¹ ∈ stabilizer G ω₀ := (stabilizer G ω₀).inv_mem hp
                let d' : Fin m → T := Subgroup.conjFinPiHom e p⁻¹ d
                have hd' : d' ∈ D := hD_conj p⁻¹ hpinv d hd
                have hconj : Subgroup.conjFinPiHom e p d' = d := by simp [d']
                obtain ⟨b', hb'sub, hb'eq⟩ := hd'
                change e b' = d' at hb'eq
                have hb'i : e b' i = 1 := by
                  have h1 : Subgroup.coordConjAut e p i (e b' i) = 1 := by
                    rw [← Subgroup.coordPermHom_conj_apply e p b' i,
                      ← Subgroup.conjFinPiHom_apply, hb'eq, hconj]
                    exact hdi
                  exact (Subgroup.coordConjAut e p i).injective (by simpa [map_one] using h1)
                have hb'j : e b' j = 1 :=
                  hb'eq.symm ▸ h d' ⟨b', hb'sub, hb'eq⟩ (hb'eq ▸ hb'i)
                rw [← hconj, ← hb'eq, Subgroup.conjFinPiHom_apply,
                  Subgroup.coordPermHom_conj_apply, hb'j, map_one]
            have hnot_eq : ∃ i j : Fin m, i ≠ j ∧ r.r i j := by
              by_contra hall
              push Not at hall
              have hle : Subgroup.socle G ≤ stabilizer G ω₀ := fun x hx ↦
                (hStab_diag ⟨x, hx⟩).mpr fun i j hij ↦ by
                  have hEq : i = j := by by_contra hne; exact hall i j hne hij
                  subst hEq; rfl
              obtain ⟨ω', hne'⟩ := exists_ne ω₀
              obtain ⟨b, hb⟩ := @exists_smul_eq _ _ _ hSocTr ω₀ ω'
              exact hne' (hb.symm.trans (hle b.2))
            by_cases hall : ∀ i j : Fin m, r.r i j
            · have hdiag₀ : ∀ b : Subgroup.socle G, b.1 ∈ stabilizer G ω₀ ↔
                  ∃ t : T, ∀ i : Fin m, e b i = α i t := fun b ↦ by
                rw [hStab_diag b]
                constructor
                · intro h
                  refine ⟨(α ⟨0, by omega⟩).symm (e b ⟨0, by omega⟩), fun i ↦ ?_⟩
                  have hi := h i ⟨0, by omega⟩ (hall i ⟨0, by omega⟩)
                  simpa [hi] using (α i).apply_symm_apply (e b i) |>.symm
                · rintro ⟨t, ht⟩ i j _
                  simp [ht i, ht j]
              exact ⟨.simpleDiagonal, hSocMin, m, T, hm2, hT,
                natCard_eq_pow_sub_one_of_fullDiagonal (by omega) e hSocTr ω₀ α hdiag₀,
                e, Subgroup.coordPermHom e,
                Subgroup.isPreprimitive_coordPermHom_of_fullDiagonal hSocMin hm2 e ω₀ α hdiag₀,
                Subgroup.coordPermHom_conj_eq_one e,
                exists_fullDiagonal_forall_of_basepoint e hSocTr ω₀ α hdiag₀⟩
            · push Not at hall
              obtain ⟨m', ℓ, d, H, G', eG, eΩ, hm', hℓ, hd2, hm_eq, hcardΩ, hHprim, hHSocMin,
                hHSocEq, ⟨T_H, hTH, hd_pow, eH, actH, hactH, hconjH, hdiagH⟩, hinter, hbase⟩ :=
                exists_compoundDiagonal_wreath hSocMin hm2 e ω₀ r α hStab_diag hinv hall hnot_eq
              let e' : Subgroup.socle G ≃* (Fin (m' * ℓ) → T) :=
                e.trans
                  { toFun := fun f idx ↦ f (finCongr hm_eq.symm idx)
                    invFun := fun g i ↦ g (finCongr hm_eq i)
                    left_inv := fun f ↦ funext fun i ↦ by simp
                    right_inv := fun g ↦ funext fun idx ↦ by simp
                    map_mul' := fun _ _ ↦ rfl }
              exact ⟨.compoundDiagonal, hSocMin, m', ℓ, d, T, H, G', hm', hℓ, hd2, hT, ⟨e'⟩,
                hcardΩ, hHprim,
                ⟨hHSocMin, ℓ, T_H, hℓ, hTH, hd_pow, eH, actH, hactH, hconjH, hdiagH⟩,
                hHSocEq, eG, eΩ, hinter, hbase⟩
          · obtain ⟨hNotReg, d, H, G', eG, eΩ, hd2, hcardΩ, hHprim, hHAS, hHSocEq,
              hinter, hbase⟩ := exists_productAction_wreath hSocMin hm2 e ω₀ hR0_bot hR0_top
            have : Nontrivial (Fin d) :=
              Finite.one_lt_card_iff_nontrivial.mp (by rw [Nat.card_fin]; omega)
            have hHSocTr : IsPretransitive (Subgroup.socle H) (Fin d) :=
              ((isQuasiPreprimitive_iff_nontrivial_and_forall_normal_ne_bot H (Fin d)).mp
                inferInstance).2 (Subgroup.socle H) inferInstance
                (socle_ne_bot_of_isQuasiPreprimitive (Fin d))
            have hHASP : IsAlmostSimplePrimitive H (Fin d) :=
              ⟨hHAS, inferInstance, fun x ↦
                ⟨IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive H x, fun hle ↦ by
                  obtain ⟨y, hy⟩ := exists_ne x
                  obtain ⟨b, hb⟩ := @exists_smul_eq _ _ _ hHSocTr x y
                  exact hy (hb.symm.trans (hle b.2))⟩⟩
            exact ⟨.productAction, hSocMin, hNotReg, m, d, T, H, G', hm2, hd2, hT, ⟨e⟩,
              hcardΩ, hHprim, hHASP, hHSocEq, eG, eΩ, hinter, hbase⟩

/-- **O'Nan–Scott Theorem** (Liebeck–Praeger–Saxl eight-type form, under standard Lean axioms):
every finite
faithful primitive permutation group $G$ acting on a nontrivial finite set $\Omega$ belongs to a
unique Liebeck–Praeger–Saxl structural type `t : MulAction.ONanScottType` (holomorph affine
$\mathrm{HA}$, almost simple $\mathrm{AS}$, simple diagonal $\mathrm{SD}$, compound diagonal
$\mathrm{CD}$, holomorph simple $\mathrm{HS}$, holomorph compound $\mathrm{HC}$, product action
$\mathrm{PA}$, or twisted wreath $\mathrm{TW}$).

References: L. L. Scott, *Representations in characteristic $p$*, Proc. Sympos. Pure Math. **37**
(1980), 319–331; M. W. Liebeck, C. E. Praeger, and J. Saxl, *On the O'Nan–Scott theorem for finite
primitive permutation groups*, J. Austral. Math. Soc. Ser. A **44** (1988), 389–396; J. D. Dixon
and B. Mortimer, *Permutation Groups*, Springer GTM **163** (1996), Chapter 4. -/
@[nolint unusedArguments]
theorem existsUnique_isOfONanScottType {G : Type u} {Ω : Type v} [Group G] [Finite G]
    [MulAction G Ω] [FaithfulSMul G Ω] [Nontrivial Ω] [Finite Ω] [IsPreprimitive G Ω] :
    ∃! t : ONanScottType, IsOfONanScottType t G Ω := by
  obtain ⟨t, ht⟩ := exists_isOfONanScottType_aux (G := G) (Ω := Ω)
  exact ⟨t, ht, fun t' ht' ↦ eq_of_isOfONanScottType ht' ht⟩

/-- Bridge from `MulAction.existsUnique_isOfONanScottType` to `MulAction.ONanScottTheoremStatement`.
-/
theorem oNanScottTheoremStatement : ONanScottTheoremStatement.{u, v} :=
  fun _ _ _ _ _ _ _ _ _ ↦ existsUnique_isOfONanScottType

/-- Existence form of the O'Nan–Scott theorem: every finite faithful primitive permutation group
$(G, \Omega)$ belongs to at least one `MulAction.ONanScottType`. -/
theorem exists_isOfONanScottType {G : Type u} {Ω : Type v} [Group G] [Finite G]
    [MulAction G Ω] [FaithfulSMul G Ω] [Nontrivial Ω] [Finite Ω] [IsPreprimitive G Ω] :
    ∃ t : ONanScottType, IsOfONanScottType t G Ω :=
  (existsUnique_isOfONanScottType (G := G) (Ω := Ω)).exists

/-- **Burnside–Galois–CFSG prime-degree dichotomy**: every finite faithful primitive permutation
group $G$ acting on $\Omega$ of prime degree $p = |\Omega|$ satisfies either:
(i) $(G, \Omega)$ is of holomorph affine type $\mathrm{HA}$, $G$ is solvable and metacyclic with
cyclic regular socle $\mathrm{Soc}(G)$ of order $p$, cyclic quotient $G / \mathrm{Soc}(G)$ of order
dividing $p - 1$, $|G| \mid p(p - 1)$, and $(G, \Omega)$ permutationally equivalent to
$\mathbb{F}_p \rtimes G_0 \le \mathrm{AGL}_1(\mathbb{F}_p)$; or
(ii) $(G, \Omega)$ is of almost simple type $\mathrm{AS}$, $G$ is non-solvable and almost simple,
$\mathrm{Soc}(G)$ acts transitively on $\Omega$ with stabilizer index $p$, and $\mathrm{Soc}(G)$
is isomorphic to a non-cyclic carrier `c.Group` on `TauCeti.CFSGIndex`. -/
@[megatheorem_corollary]
theorem prime_degree_primitive_dichotomy {G : Type u} {Ω : Type v} [Group G] [Finite G]
    [MulAction G Ω] [FaithfulSMul G Ω] [Finite Ω] [IsPreprimitive G Ω] {p : ℕ} (hp : p.Prime)
    (hcard : Nat.card Ω = p) :
    (IsHolomorphAffine G Ω ∧ Group.IsSolvable G ∧ IsCyclic (Subgroup.socle G) ∧
      Nat.card (Subgroup.socle G) = p ∧ IsCyclic (G ⧸ Subgroup.socle G) ∧
      Nat.card (G ⧸ Subgroup.socle G) ∣ p - 1 ∧ Nat.card G ∣ p * (p - 1) ∧
      ∃ G₀ : Subgroup (LinearMap.GeneralLinearGroup (ZMod p) (Fin 1 → ZMod p)),
        IsPermActionEquiv G Ω (AffineGeneralLinearGroup.semidirectSubgroup G₀) (Fin 1 → ZMod p)) ∨
    (IsAlmostSimplePrimitive G Ω ∧ ¬ Group.IsSolvable G ∧ Group.IsAlmostSimple G ∧
      IsPretransitive (Subgroup.socle G) Ω ∧
      (∀ ω : Ω, (stabilizer (Subgroup.socle G) ω).index = p) ∧
      ∃ c : TauCeti.CFSGIndex, ¬ c.IsCyclicFamily ∧ Nonempty (↥(Subgroup.socle G) ≃* c.Group)) := by
  have : Nontrivial Ω := Finite.one_lt_card_iff_nontrivial.mp (hcard ▸ hp.one_lt)
  obtain ⟨t, ht⟩ := exists_isOfONanScottType (G := G) (Ω := Ω)
  cases t with
  | holomorphAffine =>
    have : Fact p.Prime := ⟨hp⟩
    have hSC : Nat.card (Subgroup.socle G) = p := ht.2.2.1.natCard_eq.trans hcard
    obtain ⟨R₀, ⟨eQ⟩⟩ := exists_quotient_socle_mulEquiv_gl_fin_one hp hcard ht
    have hQD : Nat.card (G ⧸ Subgroup.socle G) ∣ p - 1 :=
      (Nat.card_congr eQ.toEquiv).symm ▸ natCard_dvd_of_subgroup_gl_fin_one hp R₀
    have hGD : Nat.card G ∣ p * (p - 1) := by
      rw [← Subgroup.index_mul_card (Subgroup.socle G), Subgroup.index_eq_card, hSC, mul_comm]
      exact mul_dvd_mul_left p hQD
    exact Or.inl ⟨ht, isSolvable_of_isHolomorphAffine_of_prime_degree hp hcard ht,
      isCyclic_of_prime_card hSC, hSC, eQ.isCyclic.mpr (isCyclic_of_subgroup_gl_fin_one hp R₀),
      hQD, hGD, exists_permActionEquiv_semidirect_fin_one_of_isHolomorphAffine hp hcard ht⟩
  | almostSimple =>
    have : Group.IsAlmostSimple G := ht.1
    have hNotSolv : ¬ Group.IsSolvable G := Group.IsAlmostSimple.not_isSolvable (G := G)
    have hSocNe : Subgroup.socle G ≠ ⊥ := socle_ne_bot_of_isQuasiPreprimitive Ω
    have hTr : IsPretransitive (Subgroup.socle G) Ω :=
      ((isQuasiPreprimitive_iff_nontrivial_and_forall_normal_ne_bot G Ω).mp inferInstance).2
        (Subgroup.socle G) inferInstance hSocNe
    have hIdx : ∀ ω : Ω, (stabilizer (Subgroup.socle G) ω).index = p := fun ω ↦ by
      rw [index_stabilizer, orbit_eq_univ, Set.ncard_univ, hcard]
    obtain ⟨c, hc, heqv, _, _⟩ := Group.IsAlmostSimple.exists_cfsgIndex_socle G
    exact Or.inr ⟨ht, hNotSolv, this, hTr, hIdx, c, hc, heqv⟩
  | simpleDiagonal | compoundDiagonal | holomorphSimple | holomorphCompound | productAction
  | twistedWreath =>
    exact (not_isOfONanScottType_of_prime_natCard hp hcard (by decide) (by decide) ht).elim

/-- **Burnside–Galois solvability criterion**: a finite faithful primitive permutation group $G$ of
prime degree $|\Omega| = p$ is solvable if and only if $(G, \Omega)$ has holomorph affine type
$\mathrm{HA}$. -/
theorem isSolvable_iff_isHolomorphAffine_of_prime_degree {G : Type u} {Ω : Type v} [Group G]
    [Finite G] [MulAction G Ω] [FaithfulSMul G Ω] [Finite Ω] [IsPreprimitive G Ω] {p : ℕ}
    (hp : p.Prime) (hcard : Nat.card Ω = p) :
    Group.IsSolvable G ↔ IsHolomorphAffine G Ω := by
  refine ⟨fun hSolv ↦ ?_, isSolvable_of_isHolomorphAffine_of_prime_degree hp hcard⟩
  have : Nontrivial Ω := Finite.one_lt_card_iff_nontrivial.mp (hcard ▸ hp.one_lt)
  obtain ⟨t, ht⟩ := exists_isOfONanScottType (G := G) (Ω := Ω)
  cases t with
  | holomorphAffine => exact ht
  | almostSimple =>
    have : Group.IsAlmostSimple G := ht.1
    exact absurd hSolv (Group.IsAlmostSimple.not_isSolvable (G := G))
  | simpleDiagonal | compoundDiagonal | holomorphSimple | holomorphCompound | productAction
  | twistedWreath =>
    exact (not_isOfONanScottType_of_prime_natCard hp hcard (by decide) (by decide) ht).elim

end ONanScottTheorem

/-! ### 4. Base-case (under standard Lean axioms) witnesses and hypothesis-sharpness counterexamples
-/

section StandardAxiomsWitnesses

private def aglBotZModThreeEquiv :
    AffineGeneralLinearGroup.semidirectSubgroup
        (⊥ : Subgroup (LinearMap.GeneralLinearGroup (ZMod 3) (Fin 1 → ZMod 3))) ≃*
      Multiplicative (ZMod 3) :=
  (AffineGeneralLinearGroup.semidirectSubgroupBotMulEquiv (ZMod 3) (Fin 1 → ZMod 3)).trans
    { toFun := fun f ↦ Multiplicative.ofAdd (Multiplicative.toAdd f 0)
      invFun := fun x ↦ Multiplicative.ofAdd fun _ ↦ Multiplicative.toAdd x
      left_inv := fun f ↦ by ext i; rw [Subsingleton.elim i 0]; rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }

/-- Under standard Lean axioms, positive witness: $\mathbb{F}_3 \rtimes \{1\} \le
\mathrm{AGL}_1(\mathbb{F}_3)$ acting
on $\mathrm{Fin}(1) \to \mathrm{ZMod}(3)$ has holomorph affine O'Nan–Scott type $\mathrm{HA}$. -/
theorem isHolomorphAffine_semidirectSubgroup_bot_zmod_three :
    IsHolomorphAffine
      (AffineGeneralLinearGroup.semidirectSubgroup
        (⊥ : Subgroup (LinearMap.GeneralLinearGroup (ZMod 3) (Fin 1 → ZMod 3))))
      (Fin 1 → ZMod 3) := by
  let G := AffineGeneralLinearGroup.semidirectSubgroup
    (⊥ : Subgroup (LinearMap.GeneralLinearGroup (ZMod 3) (Fin 1 → ZMod 3)))
  have hPcs : Group.IsPrimeCyclicSimple G := ⟨3, Nat.prime_three, ⟨aglBotZModThreeEquiv⟩⟩
  have hSimp : IsSimpleGroup G := hPcs.isSimpleGroup
  have hComm : IsMulCommutative G := hPcs.isMulCommutative
  have hTopMin : PaperLib.Subgroup.IsMinimalNormal (⊤ : Subgroup G) :=
    ⟨Subgroup.normal_top, top_ne_bot, fun K hK _ ↦ hK.eq_bot_or_eq_top⟩
  have hSoc : Subgroup.socle G = ⊤ := top_unique (Subgroup.le_socle_of_isMinimalNormal hTopMin)
  have hMin : PaperLib.Subgroup.IsMinimalNormal (Subgroup.socle G) := hSoc ▸ hTopMin
  have hRegSoc : IsRegular (Subgroup.socle G) (Fin 1 → ZMod 3) := by
    refine ⟨⟨0⟩, ⟨fun x y ↦ ?_⟩,
      (isSemiregular_iff_eq_one_of_smul_eq (Subgroup.socle G) (Fin 1 → ZMod 3)).mpr ?_⟩
    · have hmem : (⟨y - x, 1⟩ : AffineGeneralLinearGroup (ZMod 3) (Fin 1 → ZMod 3)) ∈ G :=
        Subgroup.mem_bot.mpr rfl
      refine ⟨⟨⟨⟨y - x, 1⟩, hmem⟩, hSoc ▸ Subgroup.mem_top _⟩, (Subgroup.mk_smul _ _ _).trans ?_⟩
      simp only [Subgroup.mk_smul, AffineGeneralLinearGroup.smul_apply, one_smul, sub_add_cancel]
    · rintro ⟨⟨g, hg⟩, _⟩ x hfix
      have hlin : g.linear = 1 := Subgroup.mem_bot.mp hg
      have htr : g.translation = 0 := by
        simpa only [Subgroup.mk_smul, AffineGeneralLinearGroup.smul_apply, hlin, one_smul,
          add_eq_right] using (Subgroup.mk_smul _ _ x).symm.trans hfix
      exact Subtype.ext (Subtype.ext (AffineGeneralLinearGroup.ext htr hlin))
  have eSoc : Subgroup.socle G ≃* (Fin 1 → Multiplicative (ZMod 3)) :=
    ((MulEquiv.subgroupCongr hSoc).trans Subgroup.topEquiv).trans <|
      (AffineGeneralLinearGroup.semidirectSubgroupBotMulEquiv (ZMod 3) (Fin 1 → ZMod 3)).trans
        { toFun := fun v i ↦ Multiplicative.ofAdd (Multiplicative.toAdd v i)
          invFun := fun f ↦ Multiplicative.ofAdd fun i ↦ Multiplicative.toAdd (f i)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_mul' := fun _ _ ↦ rfl }
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨hMin, inferInstance, hRegSoc, 3, 1, Nat.prime_three, le_rfl, ?_, ⟨eSoc⟩, ⊥,
    AffineGeneralLinearGroup.isIrreducibleLinearSubgroup_fin_one ⊥, IsPermActionEquiv.refl _ _⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_one]

/-- Under standard Lean axioms, negative witness: $\mathbb{F}_3 \rtimes \{1\} \le
\mathrm{AGL}_1(\mathbb{F}_3)$ acting
on $\mathrm{Fin}(1) \to \mathrm{ZMod}(3)$ is not of almost simple type $\mathrm{AS}$. -/
theorem not_isAlmostSimplePrimitive_semidirectSubgroup_bot_zmod_three :
    ¬ IsAlmostSimplePrimitive
      (AffineGeneralLinearGroup.semidirectSubgroup
        (⊥ : Subgroup (LinearMap.GeneralLinearGroup (ZMod 3) (Fin 1 → ZMod 3))))
      (Fin 1 → ZMod 3) := fun hAS ↦ by
  have hNA := (Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle.mp hAS.1).isNonabelianSimple
  exact hNA.not_isMulCommutative isHolomorphAffine_semidirectSubgroup_bot_zmod_three.2.1

/-- **standard Lean axioms O'Nan–Scott base case (type $\mathrm{HA}$)**: the translation group
$\mathbb{F}_3 \rtimes \{1\} \le \mathrm{AGL}_1(\mathbb{F}_3)$ acting on
$\mathrm{Fin}(1) \to \mathrm{ZMod}(3)$ is finite, faithful, and primitive on a nontrivial finite
set, and unconditionally belongs to the unique O'Nan–Scott type `.holomorphAffine`. -/
theorem existsUnique_isOfONanScottType_semidirectSubgroup_bot_zmod_three :
    let G := AffineGeneralLinearGroup.semidirectSubgroup
      (⊥ : Subgroup (LinearMap.GeneralLinearGroup (ZMod 3) (Fin 1 → ZMod 3)))
    Finite G ∧ FaithfulSMul G (Fin 1 → ZMod 3) ∧ Nontrivial (Fin 1 → ZMod 3) ∧
      IsPreprimitive G (Fin 1 → ZMod 3) ∧
      ∃! t : ONanScottType, IsOfONanScottType t G (Fin 1 → ZMod 3) := by
  let G := AffineGeneralLinearGroup.semidirectSubgroup
    (⊥ : Subgroup (LinearMap.GeneralLinearGroup (ZMod 3) (Fin 1 → ZMod 3)))
  have hPcs : Group.IsPrimeCyclicSimple G := ⟨3, Nat.prime_three, ⟨aglBotZModThreeEquiv⟩⟩
  have hFin : Finite G := hPcs.finite
  have hHA := isHolomorphAffine_semidirectSubgroup_bot_zmod_three
  have hCommSoc : IsMulCommutative (Subgroup.socle G) := hHA.2.1
  have hTr : IsPretransitive G (Fin 1 → ZMod 3) := ⟨fun x y ↦ by
    have hmem : (⟨y - x, 1⟩ : AffineGeneralLinearGroup (ZMod 3) (Fin 1 → ZMod 3)) ∈ G :=
      Subgroup.mem_bot.mpr rfl
    refine ⟨⟨⟨y - x, 1⟩, hmem⟩, ?_⟩
    simp only [Subgroup.mk_smul, AffineGeneralLinearGroup.smul_apply, one_smul, sub_add_cancel]⟩
  have hCard : Nat.card (Fin 1 → ZMod 3) = 3 := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ZMod.card, pow_one]
  have hPrim : IsPreprimitive G (Fin 1 → ZMod 3) :=
    IsPreprimitive.of_prime_card (by rw [hCard]; exact Nat.prime_three)
  have hNt : Nontrivial (Fin 1 → ZMod 3) := ⟨0, 1, fun h ↦ by
    have h0 : (0 : ZMod 3) = 1 := congrFun h 0
    revert h0; decide⟩
  refine ⟨hFin, inferInstance, hNt, hPrim, .holomorphAffine, hHA, fun t ht ↦ ?_⟩
  by_contra hne
  exact not_isOfONanScottType_of_isMulCommutative_socle hne ht

/-- Under standard Lean axioms, positive witness: $A_5$ acting on $\mathrm{Fin}(5)$ has almost
simple O'Nan–Scott
type $\mathrm{AS}$. -/
theorem isAlmostSimplePrimitive_alternatingGroup_fin_five :
    IsAlmostSimplePrimitive (alternatingGroup (Fin 5)) (Fin 5) := by
  have hPrim : IsPreprimitive (alternatingGroup (Fin 5)) (Fin 5) :=
    almostSimple_primitive_witness_alternatingGroup_fin_five.2.1
  refine ⟨inferInstance, inferInstance, fun ω ↦ ?_⟩
  have hcoat := IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive (alternatingGroup (Fin 5)) ω
  exact ⟨hcoat, fun hle ↦ hcoat.1 (top_unique (Subgroup.socle_alternatingGroup_fin_five ▸ hle))⟩

/-- Under standard Lean axioms, negative witness: $A_5$ acting on $\mathrm{Fin}(5)$ is not of
holomorph affine type
$\mathrm{HA}$. -/
theorem not_isHolomorphAffine_alternatingGroup_fin_five :
    ¬ IsHolomorphAffine (alternatingGroup (Fin 5)) (Fin 5) := fun hHA ↦ by
  have hNA := (Group.isAlmostSimple_iff_isAlmostSimpleSocle_socle.mp
    (inferInstance : Group.IsAlmostSimple (alternatingGroup (Fin 5)))).isNonabelianSimple
  exact hNA.not_isMulCommutative hHA.2.1

/-- **standard Lean axioms O'Nan–Scott base case (type $\mathrm{AS}$)**: the alternating group
$A_5$ acting on
$\mathrm{Fin}(5)$ is finite, faithful, and primitive on a nontrivial finite set, and unconditionally
belongs to the unique O'Nan–Scott type `.almostSimple`. -/
theorem existsUnique_isOfONanScottType_alternatingGroup_fin_five :
    Finite (alternatingGroup (Fin 5)) ∧ FaithfulSMul (alternatingGroup (Fin 5)) (Fin 5) ∧
      Nontrivial (Fin 5) ∧ IsPreprimitive (alternatingGroup (Fin 5)) (Fin 5) ∧
      ∃! t : ONanScottType, IsOfONanScottType t (alternatingGroup (Fin 5)) (Fin 5) := by
  have hPrim : IsPreprimitive (alternatingGroup (Fin 5)) (Fin 5) :=
    almostSimple_primitive_witness_alternatingGroup_fin_five.2.1
  refine ⟨inferInstance, inferInstance, inferInstance, hPrim, .almostSimple,
    isAlmostSimplePrimitive_alternatingGroup_fin_five, fun t ht ↦ ?_⟩
  by_cases hHA : t = .holomorphAffine
  · subst hHA; exact (not_isHolomorphAffine_alternatingGroup_fin_five ht).elim
  · by_contra hAS
    exact not_isOfONanScottType_of_prime_natCard Nat.prime_five (Nat.card_fin 5) hHA hAS ht

/-- **Under standard Lean axioms, hypothesis-sharpness counterexample (dropping
`IsPreprimitive`)**: the regular
left-translation action of $\mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ on itself is finite,
faithful, nontrivial, and regular (hence transitive), yet not primitive, and admits no
Liebeck–Praeger–Saxl O'Nan–Scott type. -/
theorem not_exists_isOfONanScottType_multiplicative_zmod_four :
    Finite (Multiplicative (ZMod 4)) ∧
      FaithfulSMul (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4)) ∧
      Nontrivial (Multiplicative (ZMod 4)) ∧
      IsRegular (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4)) ∧
      ¬ IsPreprimitive (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4)) ∧
      ¬ ∃ t : ONanScottType,
        IsOfONanScottType t (Multiplicative (ZMod 4)) (Multiplicative (ZMod 4)) := by
  have hW := not_isQuasiPreprimitive_multiplicative_zmod_four
  have hNt : Nontrivial (Multiplicative (ZMod 4)) :=
    Group.not_isCharacteristicallySimple_multiplicative_zmod_four.1
  refine ⟨inferInstance, hW.1, hNt, hW.2.1, hW.2.2.2, fun ⟨t, ht⟩ ↦ ?_⟩
  by_cases hHA : t = .holomorphAffine
  · subst hHA
    have hSocTop : Subgroup.socle (Multiplicative (ZMod 4)) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ ht.2.2.1.natCard_eq
    have hCharSoc : Group.IsCharacteristicallySimple (Subgroup.socle (Multiplicative (ZMod 4))) :=
      ht.1.isCharacteristicallySimple
    exact Group.not_isCharacteristicallySimple_multiplicative_zmod_four.2
      (Group.IsCharacteristicallySimple.of_mulEquiv
        ((MulEquiv.subgroupCongr hSocTop).trans Subgroup.topEquiv))
  · exact not_isOfONanScottType_of_isMulCommutative_socle hHA ht

private def ratScaleGL (a : ℚ) (ha : a ≠ 0) : LinearMap.GeneralLinearGroup ℚ ℚ :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    { toFun := fun x ↦ a * x
      invFun := fun x ↦ a⁻¹ * x
      left_inv := fun x ↦ by simp [inv_mul_cancel_left₀ ha]
      right_inv := fun x ↦ by simp [mul_inv_cancel_left₀ ha]
      map_add' := fun x y ↦ mul_add a x y
      map_smul' := fun r x ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring }

private lemma ratScaleGL_conj {t b : ℚ} (ht : t ≠ 0) (hb : b ≠ 0) :
    let A := ratScaleGL (b * t⁻¹) (mul_ne_zero hb (inv_ne_zero ht))
    (⟨0, A⟩ : AffineGeneralLinearGroup ℚ ℚ) * ⟨t, 1⟩ * ⟨0, A⟩⁻¹ = ⟨b, 1⟩ := by
  intro A
  refine AffineGeneralLinearGroup.ext ?_ (by simp)
  simp only [AffineGeneralLinearGroup.mul_translation, AffineGeneralLinearGroup.mul_linear,
    AffineGeneralLinearGroup.inv_translation, smul_zero, neg_zero, add_zero, zero_add]
  exact inv_mul_cancel_right₀ ht b

private lemma isPreprimitive_agl_rat : IsPreprimitive (AffineGeneralLinearGroup ℚ ℚ) ℚ := by
  have hTr : IsPretransitive (AffineGeneralLinearGroup ℚ ℚ) ℚ :=
    ⟨fun x y ↦ ⟨⟨y - x, 1⟩, by simp [AffineGeneralLinearGroup.smul_apply]⟩⟩
  rw [isPreprimitive_iff_isPretransitive_and_isCoatom_stabilizer (AffineGeneralLinearGroup ℚ ℚ)
    (0 : ℚ)]
  refine ⟨hTr, fun htop ↦ ?_, fun H hlt ↦ ?_⟩
  · have hmem : (⟨1, 1⟩ : AffineGeneralLinearGroup ℚ ℚ) ∈
        stabilizer (AffineGeneralLinearGroup ℚ ℚ) (0 : ℚ) := htop.symm ▸ Subgroup.mem_top _
    simp [mem_stabilizer_iff] at hmem
  have hLin : ∀ A : LinearMap.GeneralLinearGroup ℚ ℚ,
      (⟨0, A⟩ : AffineGeneralLinearGroup ℚ ℚ) ∈ H := fun A ↦
    hlt.le (by simp [mem_stabilizer_iff])
  obtain ⟨h, hhH, hhNot⟩ := IsConcreteLE.exists_of_lt hlt
  have htr_ne : h.translation ≠ 0 := fun h0 ↦ hhNot (by simp [mem_stabilizer_iff, h0])
  have hh_tr : (⟨h.translation, 1⟩ : AffineGeneralLinearGroup ℚ ℚ) ∈ H :=
    (AffineGeneralLinearGroup.ext (by simp) (mul_inv_cancel h.linear) :
      h * ⟨0, h.linear⁻¹⟩ = ⟨h.translation, 1⟩) ▸ H.mul_mem hhH (hLin h.linear⁻¹)
  have hAllTr : ∀ b : ℚ, (⟨b, 1⟩ : AffineGeneralLinearGroup ℚ ℚ) ∈ H := fun b ↦ by
    by_cases hb : b = 0
    · subst hb; exact H.one_mem
    · exact ratScaleGL_conj htr_ne hb ▸ H.mul_mem (H.mul_mem (hLin _) hh_tr) (H.inv_mem (hLin _))
  refine top_unique fun g _ ↦
    (AffineGeneralLinearGroup.ext (by simp) (one_mul g.linear) :
      (⟨g.translation, 1⟩ : AffineGeneralLinearGroup ℚ ℚ) * ⟨0, g.linear⟩ = g) ▸
      H.mul_mem (hAllTr g.translation) (hLin g.linear)

private lemma socle_agl_rat_eq_ker :
    Subgroup.socle (AffineGeneralLinearGroup ℚ ℚ) =
      (AffineGeneralLinearGroup.linearHom ℚ ℚ).ker := by
  let V : Subgroup (AffineGeneralLinearGroup ℚ ℚ) := (AffineGeneralLinearGroup.linearHom ℚ ℚ).ker
  have hV_ne : V ≠ ⊥ := fun hb ↦ by
    have hmem : (⟨1, 1⟩ : AffineGeneralLinearGroup ℚ ℚ) ∈ V := rfl
    rw [hb, Subgroup.mem_bot] at hmem
    exact one_ne_zero (congrArg AffineGeneralLinearGroup.translation hmem)
  have hV_min : PaperLib.Subgroup.IsMinimalNormal V := by
    refine ⟨inferInstance, hV_ne, fun K hK hKV ↦ ?_⟩
    by_cases hKb : K = ⊥
    · exact Or.inl hKb
    · refine Or.inr (le_antisymm hKV fun v hv ↦ ?_)
      obtain ⟨⟨k, hkK⟩, hk1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hKb
      have hk_lin : k.linear = 1 := hKV hkK
      have hk_tr : k.translation ≠ 0 := fun h0 ↦
        hk1 (Subtype.ext (AffineGeneralLinearGroup.ext h0 hk_lin))
      have hk_eq : k = ⟨k.translation, 1⟩ := AffineGeneralLinearGroup.ext rfl hk_lin
      by_cases hv0 : v.translation = 0
      · exact (AffineGeneralLinearGroup.ext hv0 hv : v = 1) ▸ K.one_mem
      · have hv_eq : v = ⟨v.translation, 1⟩ := AffineGeneralLinearGroup.ext rfl hv
        rw [hv_eq, ← ratScaleGL_conj hk_tr hv0, ← hk_eq]
        exact hK.conj_mem k hkK _
  have hCent : Subgroup.centralizer (V : Set (AffineGeneralLinearGroup ℚ ℚ)) ≤ V := by
    intro g hg
    have hcomm : (⟨1, 1⟩ : AffineGeneralLinearGroup ℚ ℚ) * g = g * ⟨1, 1⟩ :=
      Subgroup.mem_centralizer_iff.mp hg ⟨1, 1⟩ rfl
    have htr1 : (g.linear : ℚ →ₗ[ℚ] ℚ) 1 = 1 := by
      have h := congrArg AffineGeneralLinearGroup.translation hcomm
      simp only [AffineGeneralLinearGroup.mul_translation, one_smul] at h
      change g.linear • (1 : ℚ) = 1
      linarith
    change g.linear = 1
    refine Units.ext (LinearMap.ext fun x ↦ ?_)
    change (g.linear : ℚ →ₗ[ℚ] ℚ) x = x
    simpa only [smul_eq_mul, mul_one, htr1] using (g.linear : ℚ →ₗ[ℚ] ℚ).map_smul x (1 : ℚ)
  refine le_antisymm (Subgroup.socle_le_iff.mpr fun M hM ↦ ?_)
    (Subgroup.le_socle_of_isMinimalNormal hV_min)
  by_cases hMV : M = V
  · exact hMV.le
  · exact (hV_min.le_centralizer_of_ne hM (Ne.symm hMV)).trans hCent

/-- **Under standard Lean axioms, hypothesis-sharpness counterexample (dropping `Finite`)**:
$\mathrm{AGL}_1(\mathbb{Q})$ acting on $\mathbb{Q}$ is infinite, faithful, nontrivial, and
primitive, yet admits no finite Liebeck–Praeger–Saxl O'Nan–Scott type. -/
theorem not_exists_isOfONanScottType_agl_rat :
    Infinite (AffineGeneralLinearGroup ℚ ℚ) ∧ Infinite ℚ ∧ Nontrivial ℚ ∧
      FaithfulSMul (AffineGeneralLinearGroup ℚ ℚ) ℚ ∧
      IsPreprimitive (AffineGeneralLinearGroup ℚ ℚ) ℚ ∧
      ¬ ∃ t : ONanScottType, IsOfONanScottType t (AffineGeneralLinearGroup ℚ ℚ) ℚ := by
  have hInfG : Infinite (AffineGeneralLinearGroup ℚ ℚ) :=
    Infinite.of_injective (fun q : ℚ ↦ (⟨q, 1⟩ : AffineGeneralLinearGroup ℚ ℚ)) fun _ _ h ↦
      congrArg AffineGeneralLinearGroup.translation h
  have hSoc : Subgroup.socle (AffineGeneralLinearGroup ℚ ℚ) =
      (AffineGeneralLinearGroup.linearHom ℚ ℚ).ker := socle_agl_rat_eq_ker
  have hCommSoc : IsMulCommutative (Subgroup.socle (AffineGeneralLinearGroup ℚ ℚ)) :=
    .of_comm fun a b ↦ Subtype.ext <| by
      have ha : a.1.linear = 1 := by
        simpa only [hSoc, MonoidHom.mem_ker, AffineGeneralLinearGroup.linearHom_apply] using a.2
      have hb : b.1.linear = 1 := by
        simpa only [hSoc, MonoidHom.mem_ker, AffineGeneralLinearGroup.linearHom_apply] using b.2
      exact AffineGeneralLinearGroup.ext
        (by simp [ha, hb, add_comm]) (by simp [ha, hb])
  refine ⟨hInfG, inferInstance, inferInstance, inferInstance, isPreprimitive_agl_rat,
    fun ⟨t, ht⟩ ↦ ?_⟩
  by_cases hHA : t = .holomorphAffine
  · subst hHA
    obtain ⟨_, _, _, p, k, hp, _, hcard, _⟩ := ht
    rw [Nat.card_eq_zero_of_infinite] at hcard
    exact absurd hcard.symm (pow_ne_zero k hp.ne_zero)
  · exact not_isOfONanScottType_of_isMulCommutative_socle hHA ht

end StandardAxiomsWitnesses
end MulAction
