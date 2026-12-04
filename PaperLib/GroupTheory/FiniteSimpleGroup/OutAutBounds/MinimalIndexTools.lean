module

public import PaperLib.GroupTheory.FiniteSimpleGroup.FactorizationIndex.CoreFree
public import TauCeti.GroupTheory.DerivedCentralQuotient
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Diagonal.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Perfect
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Transvection

/-!
# Elementary Lower Bounds on Minimal Proper Subgroup Indices

This module establishes purely elementary (standard-Lean-axioms) lower bounds on the minimal proper
subgroup index $m(G) = \min\{[G : H] \mid H < G\}$ (`Group.minimalProperIndex G`) of finite simple
groups:

1. **Factorial, prime-divisor, and Legendre $p$-adic bounds**: for every finite simple group $S$
   and prime $p$, $|S| \mid m(S)!$, whence $|S| \le m(S)!$, $p \mid |S| \implies p \le m(S)$, and
   $p^k \mid |S| \implies (p - 1) k + 1 \le m(S)$ via Legendre's formula.
2. **Generalized Frobenius-kernel subgroup index bound**: if $U, T \le G$ are finite abelian
   subgroups with $T \le N_G(U)$, $U \cap T = 1$, and $T$ acting freely on
   $U \setminus \{1\}$ modulo its centralizer $C = C_T(U)$, then every subgroup $K \le G$ not
   containing $U$ satisfies $[T : C] + 1 \le [G : K]$. In particular, when $G$ is simple and
   $U \neq 1$, $[T : C] + 1 \le m(G)$.
3. **Master $\mathrm{SL}_2$-minimal-index theorem**: for any finite field $F$ with $|F| \ge 4$,
   any homomorphism $\varphi \colon \mathrm{SL}_2(F) \to S$ into a finite simple group $S$ sending
   the upper unit transvection to a nontrivial element yields $|F| + 1 \le 2 m(S)$ (and
   $|F| \le m(S)$ in characteristic $2$). When $S \cong H' / Z(H')$ is a derived central quotient,
   this descends automatically from any homomorphism $\mathrm{SL}_2(F) \to H$ injective on upper
   transvections.

## Main declarations

- `PaperLib.GroupTheory.FiniteSimpleGroup.card_dvd_index_factorial_of_isSimpleGroup`
- `PaperLib.GroupTheory.FiniteSimpleGroup.card_dvd_minimalProperIndex_factorial`
- `PaperLib.GroupTheory.FiniteSimpleGroup.card_le_minimalProperIndex_factorial`
- `PaperLib.GroupTheory.FiniteSimpleGroup.le_minimalProperIndex_of_prime_dvd_card`
- `PaperLib.GroupTheory.FiniteSimpleGroup.legendre_le_minimalProperIndex_of_prime_pow_dvd`
- `PaperLib.GroupTheory.FiniteSimpleGroup.index_ge_of_frobenius_action`
- `PaperLib.GroupTheory.FiniteSimpleGroup.minimalProperIndex_ge_of_frobenius_action`
- `PaperLib.GroupTheory.FiniteSimpleGroup.minimalProperIndex_ge_of_sl2_hom`
- `PaperLib.GroupTheory.FiniteSimpleGroup.minimalProperIndex_ge_of_sl2_hom_charTwo`
- `PaperLib.GroupTheory.FiniteSimpleGroup.minimalProperIndex_ge_of_sl2_hom_derivedCentralQuotient`

## References

- J. D. Dixon and B. Mortimer, *Permutation Groups*, Graduate Texts in Mathematics **163**,
  Springer-Verlag, New York, 1996, ISBN `0-387-94599-7`, `doi:10.1007/978-1-4612-0731-3`.
- R. W. Carter, *Simple Groups of Lie Type*, Pure and Applied Mathematics **28**, Wiley,
  London, 1972, ISBN `0-471-13735-9`.
- R. A. Wilson, *The Finite Simple Groups*, Graduate Texts in Mathematics **251**,
  Springer-Verlag, London, 2009, ISBN `978-1-84800-987-5`, `doi:10.1007/978-1-84800-988-2`.
-/

public section

open scoped commutatorElement Matrix

namespace PaperLib.GroupTheory.FiniteSimpleGroup

/-! ### 1. Factorial, Prime-Divisor, and Legendre Lower Bounds -/

section FactorialAndLegendreBounds

/-- For any finite simple group $S$ and proper subgroup $H < S$, $|S|$ divides $[S : H]!$. -/
theorem card_dvd_index_factorial_of_isSimpleGroup {S : Type*} [Group S] [Finite S]
    [IsSimpleGroup S] {H : Subgroup S} (hH : H < ⊤) :
    Nat.card S ∣ H.index.factorial := by
  let φ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
  have hker_le : φ.ker ≤ H := by
    intro g hg
    have hact : g • (QuotientGroup.mk (1 : S) : S ⧸ H) = QuotientGroup.mk (1 : S) := by
      have := DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) (QuotientGroup.mk (1 : S))
      simpa [φ] using this
    have hmk : (QuotientGroup.mk g : S ⧸ H) = QuotientGroup.mk (1 : S) := by
      simpa using hact
    simpa using QuotientGroup.eq.mp hmk.symm
  have hker : φ.ker = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker).resolve_right fun htop ↦
      hH.ne (top_unique (htop ▸ hker_le))
  have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp hker
  have hdvd : Nat.card S ∣ Nat.card (Equiv.Perm (S ⧸ H)) := by
    rw [← Nat.card_range_of_injective hinj]
    exact Subgroup.card_subgroup_dvd_card φ.range
  have hperm : Nat.card (Equiv.Perm (S ⧸ H)) = H.index.factorial := by
    classical
    have : Fintype (S ⧸ H) := Fintype.ofFinite (S ⧸ H)
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card,
      Subgroup.index_eq_card]
  rwa [hperm] at hdvd

/-- For every finite simple group $S$, $|S|$ divides $m(S)!$. -/
theorem card_dvd_minimalProperIndex_factorial (S : Type*) [Group S] [Finite S] [IsSimpleGroup S] :
    Nat.card S ∣ (Group.minimalProperIndex S).factorial := by
  have : Nontrivial S := IsSimpleGroup.toNontrivial
  obtain ⟨H, hlt, hidx⟩ := Group.exists_lt_top_index_eq_minimalProperIndex S
  exact hidx ▸ card_dvd_index_factorial_of_isSimpleGroup hlt

/-- For every finite simple group $S$, $|S| \le m(S)!$. -/
theorem card_le_minimalProperIndex_factorial (S : Type*) [Group S] [Finite S] [IsSimpleGroup S] :
    Nat.card S ≤ (Group.minimalProperIndex S).factorial :=
  Nat.le_of_dvd (Nat.factorial_pos _) (card_dvd_minimalProperIndex_factorial S)

/-- If $p$ is a prime dividing $|S|$ for a finite simple group $S$, then $p \le m(S)$. -/
theorem le_minimalProperIndex_of_prime_dvd_card {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ Nat.card S) :
    p ≤ Group.minimalProperIndex S :=
  hp.dvd_factorial.mp (hdvd.trans (card_dvd_minimalProperIndex_factorial S))

/-- **Legendre prime-power lower bound**: for a finite simple group $S$ and a prime $p$, if
$p^k \mid |S|$, then $(p - 1) k + 1 \le m(S)$. -/
theorem legendre_le_minimalProperIndex_of_prime_pow_dvd {S : Type*} [Group S] [Finite S]
    [IsSimpleGroup S] {p k : ℕ} (hp : p.Prime) (hdvd : p ^ k ∣ Nat.card S) :
    (p - 1) * k + 1 ≤ Group.minimalProperIndex S := by
  have : Nontrivial S := IsSimpleGroup.toNontrivial
  have : Fact p.Prime := ⟨hp⟩
  set m := Group.minimalProperIndex S
  have hm_ne : m ≠ 0 := by have := Group.two_le_minimalProperIndex S; omega
  have hpk : p ^ k ∣ m.factorial := hdvd.trans (card_dvd_minimalProperIndex_factorial S)
  have hle_mult : k ≤ multiplicity p m.factorial := by
    have hfin : FiniteMultiplicity p m.factorial :=
      Nat.finiteMultiplicity_iff.mpr ⟨hp.ne_one, Nat.factorial_pos m⟩
    exact hfin.pow_dvd_iff_le_multiplicity.mp hpk
  have hlt := sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hm_ne
  have hmul : (p - 1) * k ≤ (p - 1) * multiplicity p m.factorial :=
    Nat.mul_le_mul_left (p - 1) hle_mult
  omega

end FactorialAndLegendreBounds

/-! ### 2. Generalized Frobenius-Kernel Subgroup Index Bound -/

section FrobeniusActionBound

private lemma conj_comm_eq_iff {G : Type*} [Group G] {U : Subgroup G}
    (hU_comm : ∀ a ∈ U, ∀ b ∈ U, a * b = b * a)
    {t a b : G} (ha : a ∈ U) (hb : b ∈ U) (hta : t * a * t⁻¹ ∈ U)
    (heq : t * a * t⁻¹ * a⁻¹ = t * b * t⁻¹ * b⁻¹) :
    t * (a * b⁻¹) * t⁻¹ = a * b⁻¹ := by
  have hstep : t * a * t⁻¹ * (a⁻¹ * b) = t * b * t⁻¹ := by
    have h := congrArg (· * b) heq
    simpa [mul_assoc] using h
  have hc1 : t * a * t⁻¹ * (a⁻¹ * b) = (a⁻¹ * b) * (t * a * t⁻¹) :=
    hU_comm _ hta _ (U.mul_mem (U.inv_mem ha) hb)
  have hc2 : a * b⁻¹ = b⁻¹ * a := hU_comm _ ha _ (U.inv_mem hb)
  calc t * (a * b⁻¹) * t⁻¹
      = t * a * t⁻¹ * (t * b * t⁻¹)⁻¹ := by group
    _ = t * a * t⁻¹ * (t * a * t⁻¹ * (a⁻¹ * b))⁻¹ := by rw [← hstep]
    _ = t * a * t⁻¹ * ((a⁻¹ * b) * (t * a * t⁻¹))⁻¹ := by rw [hc1]
    _ = (a⁻¹ * b)⁻¹ := by group
    _ = b⁻¹ * a := by group
    _ = a * b⁻¹ := hc2.symm

private lemma index_ge_of_strict_frobenius_subgroup {B : Type*} [Group B] [Finite B]
    (U T : Subgroup B)
    (hU_comm : ∀ a ∈ U, ∀ b ∈ U, a * b = b * a)
    (hUT_top : ∀ b : B, ∃ u ∈ U, ∃ t ∈ T, b = u * t)
    (hT_norm : ∀ t ∈ T, ∀ u ∈ U, t * u * t⁻¹ ∈ U)
    (hUT_disj : U ⊓ T = ⊥)
    (hfree : ∀ t ∈ T, ∀ u ∈ U, t * u * t⁻¹ = u → u ≠ 1 → t = 1)
    (K : Subgroup B) (hKU : ¬ U ≤ K) :
    Nat.card T + 1 ≤ K.index := by
  have : Finite U := Subtype.finite
  have : Finite T := Subtype.finite
  -- Unique decomposition b = u * t with u ∈ U, t ∈ T.
  have huniq : ∀ {u₁ u₂ : B}, u₁ ∈ U → u₂ ∈ U → ∀ {t₁ t₂ : B}, t₁ ∈ T → t₂ ∈ T →
      u₁ * t₁ = u₂ * t₂ → u₁ = u₂ ∧ t₁ = t₂ := by
    intro u₁ u₂ hu₁ hu₂ t₁ t₂ ht₁ ht₂ heq
    have hmem : u₂⁻¹ * u₁ ∈ U ⊓ T := by
      refine ⟨U.mul_mem (U.inv_mem hu₂) hu₁, ?_⟩
      have : u₂⁻¹ * u₁ = t₂ * t₁⁻¹ := by
        calc u₂⁻¹ * u₁ = u₂⁻¹ * (u₁ * t₁) * t₁⁻¹ := by group
          _ = u₂⁻¹ * (u₂ * t₂) * t₁⁻¹ := by rw [heq]
          _ = t₂ * t₁⁻¹ := by group
      rw [this]
      exact T.mul_mem ht₂ (T.inv_mem ht₁)
    rw [hUT_disj, Subgroup.mem_bot] at hmem
    have hu : u₁ = u₂ := (eq_of_inv_mul_eq_one hmem).symm
    subst hu
    exact ⟨rfl, mul_left_cancel heq⟩
  -- Projection π : B →* T with kernel U.
  let π : B →* T :=
    { toFun := fun b ↦ ⟨(hUT_top b).choose_spec.2.choose,
        (hUT_top b).choose_spec.2.choose_spec.1⟩
      map_one' := by
        apply Subtype.ext
        have h1 := (hUT_top 1).choose_spec.2.choose_spec.2
        exact (huniq (hUT_top 1).choose_spec.1 U.one_mem
          (hUT_top 1).choose_spec.2.choose_spec.1 T.one_mem (h1.symm.trans (mul_one 1).symm)).2
      map_mul' := fun a b ↦ by
        apply Subtype.ext
        have ha := (hUT_top a).choose_spec
        have hb := (hUT_top b).choose_spec
        have hab := (hUT_top (a * b)).choose_spec
        set u₁ := (hUT_top a).choose
        set t₁ := ha.2.choose
        set u₂ := (hUT_top b).choose
        set t₂ := hb.2.choose
        set u₃ := (hUT_top (a * b)).choose
        set t₃ := hab.2.choose
        have heq : u₃ * t₃ = (u₁ * (t₁ * u₂ * t₁⁻¹)) * (t₁ * t₂) := by
          calc u₃ * t₃ = a * b := hab.2.choose_spec.2.symm
            _ = (u₁ * t₁) * (u₂ * t₂) := by rw [ha.2.choose_spec.2, hb.2.choose_spec.2]
            _ = (u₁ * (t₁ * u₂ * t₁⁻¹)) * (t₁ * t₂) := by group
        exact (huniq hab.1 (U.mul_mem ha.1 (hT_norm t₁ ha.2.choose_spec.1 u₂ hb.1))
          hab.2.choose_spec.1 (T.mul_mem ha.2.choose_spec.1 hb.2.choose_spec.1) heq).2 }
  have hπ_apply : ∀ {u t : B}, u ∈ U → t ∈ T → (π (u * t) : B) = t := by
    intro u t hu ht
    have h := (hUT_top (u * t)).choose_spec
    exact (huniq h.1 hu h.2.choose_spec.1 ht h.2.choose_spec.2.symm).2
  have hπ_ker : π.ker = U := by
    ext b
    rw [MonoidHom.mem_ker]
    constructor
    · intro hb
      obtain ⟨u, hu, t, ht, rfl⟩ := hUT_top b
      have ht1 : t = 1 := by
        have := congrArg Subtype.val hb
        rw [hπ_apply hu ht] at this
        exact this
      simpa [ht1] using hu
    · intro hb
      apply Subtype.ext
      simpa using hπ_apply hb T.one_mem
  -- Restrict π to K: ker(π|_K) = K ⊓ U, image Q = K.map π ≤ T.
  let V : Subgroup U := K.subgroupOf U
  let Q : Subgroup T := K.map π
  have hcard_B : Nat.card B = Nat.card U * Nat.card T := by
    have hsurj : Function.Surjective π := fun t ↦ ⟨t.1, Subtype.ext (by
      simpa using hπ_apply U.one_mem t.2)⟩
    have hq := Subgroup.card_mul_index π.ker
    have e := QuotientGroup.quotientKerEquivOfSurjective π hsurj
    rw [Subgroup.index_eq_card, Nat.card_congr e.toEquiv, hπ_ker] at hq
    exact hq.symm
  have hcard_K : Nat.card K = Nat.card V * Nat.card Q := by
    let πK : K →* Q := (π.comp K.subtype).codRestrict Q fun k ↦ ⟨k.1, k.2, rfl⟩
    have hsurj : Function.Surjective πK := by
      rintro ⟨_, ⟨k, hk, rfl⟩⟩
      exact ⟨⟨k, hk⟩, rfl⟩
    have hq := Subgroup.card_mul_index πK.ker
    rw [Subgroup.index_eq_card,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective πK hsurj).toEquiv] at hq
    have eker : πK.ker ≃ V :=
      { toFun := fun k ↦
          ⟨⟨k.1.1, by
              have hk : π k.1.1 = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp k.2)
              exact hπ_ker ▸ (MonoidHom.mem_ker.mpr hk)⟩,
            k.1.2⟩
        invFun := fun v ↦
          ⟨⟨v.1.1, v.2⟩, by
            rw [MonoidHom.mem_ker]
            apply Subtype.ext
            change π v.1.1 = 1
            exact MonoidHom.mem_ker.mp (hπ_ker.symm ▸ v.1.2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr eker] at hq
    exact hq.symm
  -- Index formula: [B : K] = [U : V] * [T : Q].
  have hidx_eq : K.index = V.index * Q.index := by
    have hKpos : 0 < Nat.card K := Nat.card_pos
    apply Nat.eq_of_mul_eq_mul_left hKpos
    calc Nat.card K * K.index = Nat.card B := Subgroup.card_mul_index K
      _ = Nat.card U * Nat.card T := hcard_B
      _ = (Nat.card V * V.index) * (Nat.card Q * Q.index) := by
          rw [Subgroup.card_mul_index V, Subgroup.card_mul_index Q]
      _ = (Nat.card V * Nat.card Q) * (V.index * Q.index) := by ring
      _ = Nat.card K * (V.index * Q.index) := by rw [hcard_K]
  -- V is a proper normal subgroup of U.
  have hV_ne_top : V ≠ ⊤ := by
    intro htop
    apply hKU
    intro u hu
    have hmem : (⟨u, hu⟩ : U) ∈ V := by rw [htop]; trivial
    exact hmem
  have hV_idx_ge2 : 2 ≤ V.index := by
    have hpos : 0 < V.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
    have hne1 : V.index ≠ 1 := fun h1 ↦ hV_ne_top (Subgroup.index_eq_one.mp h1)
    omega
  have : V.Normal := ⟨fun v hv u ↦ by
    change (u * v * u⁻¹ : U).1 ∈ K
    have : (u * v * u⁻¹ : U).1 = v.1 := by
      have hc := hU_comm u.1 u.2 v.1 v.2
      calc u.1 * v.1 * u.1⁻¹ = v.1 * u.1 * u.1⁻¹ := by rw [hc]
        _ = v.1 := by group
    exact this ▸ hv⟩
  -- For any t ∈ Q, conjugation by t preserves V.
  have hQ_norm_V : ∀ t : Q, ∀ v : U, v ∈ V →
      (⟨t.1.1 * v.1 * t.1.1⁻¹, hT_norm t.1.1 t.1.2 v.1 v.2⟩ : U) ∈ V := by
    intro t v hv
    obtain ⟨k, hkK, hkπ⟩ := t.2
    obtain ⟨u₀, hu₀, t₀, ht₀, rfl⟩ := hUT_top k
    have ht0 : t₀ = t.1.1 := by
      have := congrArg Subtype.val hkπ
      rw [hπ_apply hu₀ ht₀] at this
      exact this
    change t.1.1 * v.1 * t.1.1⁻¹ ∈ K
    rw [← ht0]
    have hconj : (u₀ * t₀) * v.1 * (u₀ * t₀)⁻¹ = t₀ * v.1 * t₀⁻¹ := by
      have hv' : t₀ * v.1 * t₀⁻¹ ∈ U := hT_norm t₀ ht₀ v.1 v.2
      have hc := hU_comm u₀ hu₀ (t₀ * v.1 * t₀⁻¹) hv'
      calc (u₀ * t₀) * v.1 * (u₀ * t₀)⁻¹ = u₀ * (t₀ * v.1 * t₀⁻¹) * u₀⁻¹ := by group
        _ = (t₀ * v.1 * t₀⁻¹) * u₀ * u₀⁻¹ := by rw [hc]
        _ = t₀ * v.1 * t₀⁻¹ := by group
    rw [← hconj]
    exact K.mul_mem (K.mul_mem hkK hv) (K.inv_mem hkK)
  -- Conjugation by t ∈ Q acts freely on non-identity cosets in U ⧸ V.
  have hQ_free_coset : ∀ t : Q, ∀ u : U,
      (⟨t.1.1 * u.1 * t.1.1⁻¹, hT_norm t.1.1 t.1.2 u.1 u.2⟩ : U) * u⁻¹ ∈ V →
      u ∉ V → t = 1 := by
    intro t u hcomm huV
    by_contra ht1
    have ht_ne : t.1.1 ≠ 1 := fun h ↦ ht1 (Subtype.ext (Subtype.ext h))
    let φ : V → V := fun v ↦
      ⟨⟨t.1.1 * v.1.1 * t.1.1⁻¹, hT_norm t.1.1 t.1.2 v.1.1 v.1.2⟩ * v.1⁻¹,
        V.mul_mem (hQ_norm_V t v.1 v.2) (V.inv_mem v.2)⟩
    have hφ_inj : Function.Injective φ := fun v₁ v₂ h ↦ by
      have hval : t.1.1 * v₁.1.1 * t.1.1⁻¹ * v₁.1.1⁻¹ = t.1.1 * v₂.1.1 * t.1.1⁻¹ * v₂.1.1⁻¹ :=
        congrArg (fun x : V ↦ x.1.1) h
      have hdiff := conj_comm_eq_iff hU_comm v₁.1.2 v₂.1.2
        (hT_norm t.1.1 t.1.2 v₁.1.1 v₁.1.2) hval
      have hne : v₁.1.1 * v₂.1.1⁻¹ = 1 := by
        by_contra hne1
        exact ht_ne (hfree t.1.1 t.1.2 _ (U.mul_mem v₁.1.2 (U.inv_mem v₂.1.2)) hdiff hne1)
      exact Subtype.ext (Subtype.ext (eq_of_mul_inv_eq_one hne))
    have : Finite V := Subtype.finite
    have hφ_surj : Function.Surjective φ := Finite.injective_iff_surjective.mp hφ_inj
    obtain ⟨v, hv⟩ := hφ_surj ⟨_, hcomm⟩
    have hv_val : t.1.1 * u.1 * t.1.1⁻¹ * u.1⁻¹ = t.1.1 * v.1.1 * t.1.1⁻¹ * v.1.1⁻¹ :=
      (congrArg (fun x : V ↦ x.1.1) hv).symm
    have hfix := conj_comm_eq_iff hU_comm u.2 v.1.2
      (hT_norm t.1.1 t.1.2 u.1 u.2) hv_val
    have huv : u.1 * v.1.1⁻¹ = 1 := by
      by_contra hne1
      exact ht_ne (hfree t.1.1 t.1.2 _ (U.mul_mem u.2 (U.inv_mem v.1.2)) hfix hne1)
    have hu_eq_v : u = v.1 := Subtype.ext (eq_of_mul_inv_eq_one huv)
    exact huV (hu_eq_v ▸ v.2)
  -- Pick u₀ ∈ U \ V and map Q injectively into {c : U ⧸ V // c ≠ 1}.
  have hex : ∃ u₀ : U, u₀ ∉ V := by
    by_contra hall; push Not at hall
    exact hV_ne_top (eq_top_iff.mpr fun u _ ↦ hall u)
  obtain ⟨u₀, hu₀⟩ := hex
  let X := {c : U ⧸ V // c ≠ 1}
  let ψ : Q → X := fun t ↦
    ⟨QuotientGroup.mk ⟨t.1.1 * u₀.1 * t.1.1⁻¹, hT_norm t.1.1 t.1.2 u₀.1 u₀.2⟩, by
      intro h1
      have hmem : (⟨t.1.1 * u₀.1 * t.1.1⁻¹, hT_norm t.1.1 t.1.2 u₀.1 u₀.2⟩ : U) ∈ V :=
        (QuotientGroup.eq_one_iff _).mp h1
      have hu0_mem : u₀ ∈ V := by
        have hinv := hQ_norm_V t⁻¹ _ hmem
        have heq : (⟨(t⁻¹).1.1 * (t.1.1 * u₀.1 * t.1.1⁻¹) * (t⁻¹).1.1⁻¹,
            hT_norm (t⁻¹).1.1 (t⁻¹).1.2 _ (hT_norm t.1.1 t.1.2 u₀.1 u₀.2)⟩ : U) = u₀ := by
          apply Subtype.ext
          change t.1.1⁻¹ * (t.1.1 * u₀.1 * t.1.1⁻¹) * (t.1.1⁻¹)⁻¹ = u₀.1
          group
        rwa [heq] at hinv
      exact hu₀ hu0_mem⟩
  have hψ_inj : Function.Injective ψ := fun t₁ t₂ h ↦ by
    have hmk : (QuotientGroup.mk
        (⟨t₁.1.1 * u₀.1 * t₁.1.1⁻¹, hT_norm t₁.1.1 t₁.1.2 u₀.1 u₀.2⟩ : U) : U ⧸ V) =
        QuotientGroup.mk ⟨t₂.1.1 * u₀.1 * t₂.1.1⁻¹, hT_norm t₂.1.1 t₂.1.2 u₀.1 u₀.2⟩ :=
      congrArg Subtype.val h
    have hdiff : (⟨t₂.1.1 * u₀.1 * t₂.1.1⁻¹, hT_norm t₂.1.1 t₂.1.2 u₀.1 u₀.2⟩ : U)⁻¹ *
        ⟨t₁.1.1 * u₀.1 * t₁.1.1⁻¹, hT_norm t₁.1.1 t₁.1.2 u₀.1 u₀.2⟩ ∈ V :=
      QuotientGroup.eq.mp hmk.symm
    have hconj : (⟨(t₂⁻¹ * t₁).1.1 * u₀.1 * (t₂⁻¹ * t₁).1.1⁻¹,
        hT_norm (t₂⁻¹ * t₁).1.1 (t₂⁻¹ * t₁).1.2 u₀.1 u₀.2⟩ : U) * u₀⁻¹ ∈ V := by
      have h1 := hQ_norm_V t₂⁻¹ _ hdiff
      let dU : U := (⟨t₂.1.1 * u₀.1 * t₂.1.1⁻¹, hT_norm t₂.1.1 t₂.1.2 u₀.1 u₀.2⟩ : U)⁻¹ *
        ⟨t₁.1.1 * u₀.1 * t₁.1.1⁻¹, hT_norm t₁.1.1 t₁.1.2 u₀.1 u₀.2⟩
      have heq : (⟨(t₂⁻¹).1.1 * dU.1 * (t₂⁻¹).1.1⁻¹,
          hT_norm (t₂⁻¹).1.1 (t₂⁻¹).1.2 dU.1 dU.2⟩ : U) =
          (⟨(t₂⁻¹ * t₁).1.1 * u₀.1 * (t₂⁻¹ * t₁).1.1⁻¹,
            hT_norm (t₂⁻¹ * t₁).1.1 (t₂⁻¹ * t₁).1.2 u₀.1 u₀.2⟩ : U) * u₀⁻¹ := by
        apply Subtype.ext
        change t₂.1.1⁻¹ * ((t₂.1.1 * u₀.1 * t₂.1.1⁻¹)⁻¹ * (t₁.1.1 * u₀.1 * t₁.1.1⁻¹)) *
            (t₂.1.1⁻¹)⁻¹ = (t₂.1.1⁻¹ * t₁.1.1) * u₀.1 * (t₂.1.1⁻¹ * t₁.1.1)⁻¹ * u₀.1⁻¹
        have hprod : t₂.1.1⁻¹ * ((t₂.1.1 * u₀.1 * t₂.1.1⁻¹)⁻¹ * (t₁.1.1 * u₀.1 * t₁.1.1⁻¹)) *
            (t₂.1.1⁻¹)⁻¹ = u₀.1⁻¹ * ((t₂.1.1⁻¹ * t₁.1.1) * u₀.1 * (t₂.1.1⁻¹ * t₁.1.1)⁻¹) := by
          group
        rw [hprod]
        exact hU_comm u₀.1⁻¹ (U.inv_mem u₀.2) _
          (hT_norm (t₂⁻¹ * t₁).1.1 (t₂⁻¹ * t₁).1.2 u₀.1 u₀.2)
      rwa [heq] at h1
    exact (eq_of_inv_mul_eq_one (hQ_free_coset (t₂⁻¹ * t₁) u₀ hconj hu₀)).symm
  have : Finite X := Subtype.finite
  have hQ_le_X : Nat.card Q ≤ Nat.card X := Nat.card_le_card_of_injective ψ hψ_inj
  have hcard_X : Nat.card X = V.index - 1 := by
    classical
    have : Fintype (U ⧸ V) := Fintype.ofFinite (U ⧸ V)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      ← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
  have hQ_le : Nat.card Q + 1 ≤ V.index := by omega
  have hQidx_pos : 1 ≤ Q.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  calc Nat.card T + 1 = Nat.card Q * Q.index + 1 := by rw [Subgroup.card_mul_index Q]
    _ ≤ Nat.card Q * Q.index + Q.index := by omega
    _ = (Nat.card Q + 1) * Q.index := by ring
    _ ≤ V.index * Q.index := Nat.mul_le_mul_right Q.index hQ_le
    _ = K.index := hidx_eq.symm

/-- **Generalized Frobenius-kernel subgroup index bound**: let $G$ be a finite group with abelian
subgroups $U, T \le G$ such that $T$ normalizes $U$, $U \cap T = \bot$, and
every $t \in T$ fixing a non-identity element of $U$ by conjugation lies in
$C = \{t \in T \mid \forall u \in U, t u t^{-1} = u\}$. Then every subgroup $K \le G$ not
containing $U$ satisfies $[T : C] + 1 \le [G : K]$. -/
theorem index_ge_of_frobenius_action {G : Type*} [Group G] [Finite G]
    (U T : Subgroup G) (C : Subgroup T)
    (hC : ∀ t : T, t ∈ C ↔ ∀ u ∈ U, t.1 * u * t.1⁻¹ = u)
    (hU_comm : ∀ a ∈ U, ∀ b ∈ U, a * b = b * a)
    (hT_comm : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a)
    (hT_norm : ∀ t ∈ T, ∀ u ∈ U, t * u * t⁻¹ ∈ U)
    (hUT_disj : U ⊓ T = ⊥)
    (hfree : ∀ t ∈ T, ∀ u ∈ U, t * u * t⁻¹ = u → u ≠ 1 → ∀ x ∈ U, t * x * t⁻¹ = x)
    (K : Subgroup G) (hKU : ¬ U ≤ K) :
    C.index + 1 ≤ K.index := by
  have : C.Normal := ⟨fun c hc t ↦ (hC _).mpr fun u hu ↦ by
    have hct : t.1 * c.1 * t.1⁻¹ = c.1 := by
      have h := hT_comm t.1 t.2 c.1 c.2
      calc t.1 * c.1 * t.1⁻¹ = c.1 * t.1 * t.1⁻¹ := by rw [h]
        _ = c.1 := by group
    change (t.1 * c.1 * t.1⁻¹) * u * (t.1 * c.1 * t.1⁻¹)⁻¹ = u
    rw [hct]; exact (hC c).mp hc u hu⟩
  -- Form the semidirect subgroup B = U * T ≤ G.
  let B : Subgroup G :=
    { carrier := {g | ∃ u ∈ U, ∃ t ∈ T, g = u * t}
      one_mem' := ⟨1, U.one_mem, 1, T.one_mem, (mul_one 1).symm⟩
      mul_mem' := by
        rintro _ _ ⟨u₁, hu₁, t₁, ht₁, rfl⟩ ⟨u₂, hu₂, t₂, ht₂, rfl⟩
        refine ⟨u₁ * (t₁ * u₂ * t₁⁻¹), U.mul_mem hu₁ (hT_norm t₁ ht₁ u₂ hu₂),
          t₁ * t₂, T.mul_mem ht₁ ht₂, by group⟩
      inv_mem' := by
        rintro _ ⟨u, hu, t, ht, rfl⟩
        refine ⟨t⁻¹ * u⁻¹ * t, by
            simpa only [inv_inv] using hT_norm t⁻¹ (T.inv_mem ht) u⁻¹ (U.inv_mem hu),
          t⁻¹, T.inv_mem ht, by group⟩ }
  -- Reduce [G : K] to [B : K ∩ B].
  let KB : Subgroup B := K.subgroupOf B
  have hrel_le : KB.index ≤ K.index := by
    have hcard : Nat.card (B ⧸ KB) ≤ Nat.card (G ⧸ K) := by
      let f : B ⧸ KB → G ⧸ K := fun q ↦ Quotient.liftOn q
        (fun b : B ↦ (QuotientGroup.mk b.1 : G ⧸ K)) fun a b hab ↦
          QuotientGroup.eq.mpr (by
            have h : a⁻¹ * b ∈ KB := (QuotientGroup.leftRel_apply).mp hab
            exact h)
      have hinj : Function.Injective f := by
        intro x y hxy
        induction x using QuotientGroup.induction_on with | H a =>
        induction y using QuotientGroup.induction_on with | H b =>
        have h : (QuotientGroup.mk a.1 : G ⧸ K) = QuotientGroup.mk b.1 := hxy
        exact QuotientGroup.eq.mpr (show (a⁻¹ * b : B).1 ∈ K from QuotientGroup.eq.mp h)
      exact Nat.card_le_card_of_injective f hinj
    simpa only [Subgroup.index_eq_card] using hcard
  suffices hB : C.index + 1 ≤ KB.index from hB.trans hrel_le
  -- Lift U, T, C inside B.
  let UB : Subgroup B := U.subgroupOf B
  let TB : Subgroup B := T.subgroupOf B
  let CB : Subgroup B :=
    { carrier := {b | ∃ t : C, b.1 = t.1.1}
      one_mem' := ⟨1, rfl⟩
      mul_mem' := by rintro _ _ ⟨t₁, h₁⟩ ⟨t₂, h₂⟩; exact ⟨t₁ * t₂, by simp [h₁, h₂]⟩
      inv_mem' := by rintro _ ⟨t, h⟩; exact ⟨t⁻¹, by simp [h]⟩ }
  have hCB_central : ∀ c ∈ CB, ∀ b : B, c * b = b * c := by
    rintro c ⟨t, ht⟩ b
    obtain ⟨u, hu, t', ht', hb⟩ := b.2
    apply Subtype.ext
    change c.1 * b.1 = b.1 * c.1
    rw [ht, hb]
    have hcu : t.1.1 * u = u * t.1.1 := by
      have := (hC t.1).mp t.2 u hu
      calc t.1.1 * u = t.1.1 * u * t.1.1⁻¹ * t.1.1 := by group
        _ = u * t.1.1 := by rw [this]
    have hct : t.1.1 * t' = t' * t.1.1 := hT_comm t.1.1 t.1.2 t' ht'
    calc t.1.1 * (u * t') = (t.1.1 * u) * t' := by group
      _ = u * (t.1.1 * t') := by rw [hcu]; group
      _ = u * (t' * t.1.1) := by rw [hct]
      _ = u * t' * t.1.1 := by group
  have : CB.Normal := ⟨fun c hc b ↦ by
    have := hCB_central c hc b
    simpa [← this] using hc⟩
  have hKB_not_UB : ¬ UB ≤ KB := fun hle ↦ hKU fun u hu ↦
    hle (x := ⟨u, u, hu, 1, T.one_mem, (mul_one u).symm⟩) hu
  -- Case split on whether UB ≤ KB ⊔ CB.
  by_cases hUC : ∀ u ∈ UB, ∃ c ∈ CB, u * c ∈ KB
  · -- Case 1: Every element of KB has its T-component in CB.
    have hKB_le : ∀ b ∈ KB, ∃ u ∈ UB, ∃ c ∈ CB, b = u * c := by
      intro b hbK
      obtain ⟨u₀, hu₀, t₀, ht₀, hb⟩ := b.2
      let u₀B : B := ⟨u₀, u₀, hu₀, 1, T.one_mem, (mul_one u₀).symm⟩
      let t₀B : B := ⟨t₀, 1, U.one_mem, t₀, ht₀, (one_mul t₀).symm⟩
      have hb_eq : b = u₀B * t₀B := Subtype.ext hb
      by_cases htC : (⟨t₀, ht₀⟩ : T) ∈ C
      · exact ⟨u₀B, hu₀, t₀B, ⟨⟨⟨t₀, ht₀⟩, htC⟩, rfl⟩, hb_eq⟩
      · exfalso
        let φ : U → U := fun u ↦
          ⟨t₀ * u.1 * t₀⁻¹ * u.1⁻¹, U.mul_mem (hT_norm t₀ ht₀ u.1 u.2) (U.inv_mem u.2)⟩
        have hφ_inj : Function.Injective φ := fun u₁ u₂ h ↦ by
          have hval : t₀ * u₁.1 * t₀⁻¹ * u₁.1⁻¹ = t₀ * u₂.1 * t₀⁻¹ * u₂.1⁻¹ :=
            congrArg Subtype.val h
          have hfix := conj_comm_eq_iff hU_comm u₁.2 u₂.2
            (hT_norm t₀ ht₀ u₁.1 u₁.2) hval
          have h1 : u₁.1 * u₂.1⁻¹ = 1 := by
            by_contra hne
            exact htC ((hC ⟨t₀, ht₀⟩).mpr
              (hfree t₀ ht₀ _ (U.mul_mem u₁.2 (U.inv_mem u₂.2)) hfix hne))
          exact Subtype.ext (eq_of_mul_inv_eq_one h1)
        have : Finite U := Subtype.finite
        have hφ_surj := Finite.injective_iff_surjective.mp hφ_inj
        apply hKB_not_UB
        intro w hw
        obtain ⟨u, hu⟩ := hφ_surj ⟨w.1, hw⟩
        let uB : B := ⟨u.1, u.1, u.2, 1, T.one_mem, (mul_one u.1).symm⟩
        obtain ⟨c, hcCB, hucK⟩ := hUC uB u.2
        have hcomm_mem : b * (uB * c) * b⁻¹ * (uB * c)⁻¹ ∈ KB :=
          KB.mul_mem (KB.mul_mem (KB.mul_mem hbK hucK) (KB.inv_mem hbK)) (KB.inv_mem hucK)
        have hcomm_eq : b * (uB * c) * b⁻¹ * (uB * c)⁻¹ = w := by
          have hc_b : c * b⁻¹ = b⁻¹ * c := hCB_central c hcCB b⁻¹
          apply Subtype.ext
          have h1 : (b * (uB * c) * b⁻¹ * (uB * c)⁻¹ : B) = b * uB * b⁻¹ * uB⁻¹ := by
            calc b * (uB * c) * b⁻¹ * (uB * c)⁻¹
                = b * uB * (c * b⁻¹) * c⁻¹ * uB⁻¹ := by group
              _ = b * uB * (b⁻¹ * c) * c⁻¹ * uB⁻¹ := by rw [hc_b]
              _ = b * uB * b⁻¹ * uB⁻¹ := by group
          rw [h1, hb_eq]
          change u₀ * t₀ * u.1 * (u₀ * t₀)⁻¹ * u.1⁻¹ = w.1
          have htu : t₀ * u.1 * t₀⁻¹ ∈ U := hT_norm t₀ ht₀ u.1 u.2
          have hc0 := hU_comm u₀ hu₀ (t₀ * u.1 * t₀⁻¹) htu
          calc u₀ * t₀ * u.1 * (u₀ * t₀)⁻¹ * u.1⁻¹
              = u₀ * (t₀ * u.1 * t₀⁻¹) * u₀⁻¹ * u.1⁻¹ := by group
            _ = (t₀ * u.1 * t₀⁻¹) * u₀ * u₀⁻¹ * u.1⁻¹ := by rw [hc0]
            _ = t₀ * u.1 * t₀⁻¹ * u.1⁻¹ := by group
            _ = w.1 := congrArg Subtype.val hu
        exact hcomm_eq ▸ hcomm_mem
    -- Now KB < UB ⊔ CB, and [B : UB ⊔ CB] = C.index, so [B : KB] ≥ 2 * C.index ≥ C.index + 1.
    let UC : Subgroup B :=
      { carrier := {b | ∃ u ∈ UB, ∃ c ∈ CB, b = u * c}
        one_mem' := ⟨1, UB.one_mem, 1, CB.one_mem, (mul_one 1).symm⟩
        mul_mem' := by
          rintro _ _ ⟨u₁, hu₁, c₁, hc₁, rfl⟩ ⟨u₂, hu₂, c₂, hc₂, rfl⟩
          refine ⟨u₁ * u₂, UB.mul_mem hu₁ hu₂, c₁ * c₂, CB.mul_mem hc₁ hc₂, ?_⟩
          have hc := hCB_central c₁ hc₁ u₂
          calc u₁ * c₁ * (u₂ * c₂) = u₁ * (c₁ * u₂) * c₂ := by group
            _ = u₁ * (u₂ * c₁) * c₂ := by rw [hc]
            _ = u₁ * u₂ * (c₁ * c₂) := by group
        inv_mem' := by
          rintro _ ⟨u, hu, c, hc, rfl⟩
          refine ⟨u⁻¹, UB.inv_mem hu, c⁻¹, CB.inv_mem hc, ?_⟩
          have hci := hCB_central c⁻¹ (CB.inv_mem hc) u⁻¹
          calc (u * c)⁻¹ = c⁻¹ * u⁻¹ := by group
            _ = u⁻¹ * c⁻¹ := hci }
    have hKB_le_UC : KB ≤ UC := hKB_le
    have hKB_ne_UC : KB ≠ UC := fun heq ↦ hKB_not_UB fun u hu ↦
      heq ▸ ⟨u, hu, 1, CB.one_mem, (mul_one u).symm⟩
    have hcard_lt : Nat.card KB < Nat.card UC := by
      have hle : Nat.card KB ≤ Nat.card UC := Subgroup.card_le_of_le hKB_le_UC
      refine lt_of_le_of_ne hle fun hcard_eq ↦ hKB_ne_UC ?_
      exact Subgroup.eq_of_le_of_card_ge hKB_le_UC hcard_eq.ge
    have hUC_idx : UC.index = C.index := by
      let φ : B →* T ⧸ C :=
        { toFun := fun b ↦ QuotientGroup.mk ⟨b.2.choose_spec.2.choose,
            b.2.choose_spec.2.choose_spec.1⟩
          map_one' := by
            have h1 := (1 : B).2.choose_spec
            set u1 : G := (1 : B).2.choose
            set t1 : G := h1.2.choose
            have h1eq : (1 : G) = u1 * t1 := h1.2.choose_spec.2
            have hmem : u1⁻¹ ∈ U ⊓ T := by
              refine ⟨U.inv_mem h1.1, ?_⟩
              have heq : u1⁻¹ = t1 := by
                calc u1⁻¹ = u1⁻¹ * (1 : G) := by group
                  _ = u1⁻¹ * (u1 * t1) := by rw [h1eq]
                  _ = t1 := by group
              rw [heq]; exact h1.2.choose_spec.1
            rw [hUT_disj, Subgroup.mem_bot] at hmem
            have hu1 : u1 = 1 := inv_eq_one.mp hmem
            have ht1 : t1 = 1 := by
              rw [hu1, one_mul] at h1eq; exact h1eq.symm
            change QuotientGroup.mk (⟨t1, h1.2.choose_spec.1⟩ : T) = 1
            rw [QuotientGroup.eq_one_iff]
            have : (⟨t1, h1.2.choose_spec.1⟩ : T) = 1 := Subtype.ext ht1
            exact this ▸ C.one_mem
          map_mul' := fun a b ↦ by
            have ha := a.2.choose_spec
            have hb := b.2.choose_spec
            have hab := (a * b).2.choose_spec
            set u₁ := a.2.choose; set t₁ := ha.2.choose
            set u₂ := b.2.choose; set t₂ := hb.2.choose
            set u₃ := (a * b).2.choose; set t₃ := hab.2.choose
            have heq : u₃ * t₃ = (u₁ * (t₁ * u₂ * t₁⁻¹)) * (t₁ * t₂) := by
              calc u₃ * t₃ = a.1 * b.1 := hab.2.choose_spec.2.symm
                _ = (u₁ * t₁) * (u₂ * t₂) := by rw [ha.2.choose_spec.2, hb.2.choose_spec.2]
                _ = (u₁ * (t₁ * u₂ * t₁⁻¹)) * (t₁ * t₂) := by group
            have hmem : (u₁ * (t₁ * u₂ * t₁⁻¹))⁻¹ * u₃ ∈ U ⊓ T := by
              refine ⟨U.mul_mem (U.inv_mem (U.mul_mem ha.1
                (hT_norm t₁ ha.2.choose_spec.1 u₂ hb.1))) hab.1, ?_⟩
              have h2 : (u₁ * (t₁ * u₂ * t₁⁻¹))⁻¹ * u₃ = (t₁ * t₂) * t₃⁻¹ := by
                calc (u₁ * (t₁ * u₂ * t₁⁻¹))⁻¹ * u₃
                    = (u₁ * (t₁ * u₂ * t₁⁻¹))⁻¹ * (u₃ * t₃) * t₃⁻¹ := by group
                  _ = (u₁ * (t₁ * u₂ * t₁⁻¹))⁻¹ *
                      ((u₁ * (t₁ * u₂ * t₁⁻¹)) * (t₁ * t₂)) * t₃⁻¹ := by rw [heq]
                  _ = (t₁ * t₂) * t₃⁻¹ := by group
              rw [h2]
              exact T.mul_mem (T.mul_mem ha.2.choose_spec.1 hb.2.choose_spec.1)
                (T.inv_mem hab.2.choose_spec.1)
            rw [hUT_disj, Subgroup.mem_bot] at hmem
            have hu3 : u₃ = u₁ * (t₁ * u₂ * t₁⁻¹) := (eq_of_inv_mul_eq_one hmem).symm
            have ht3 : t₃ = t₁ * t₂ := mul_left_cancel (hu3 ▸ heq)
            have hteq : (⟨t₃, hab.2.choose_spec.1⟩ : T) =
                ⟨t₁, ha.2.choose_spec.1⟩ * ⟨t₂, hb.2.choose_spec.1⟩ := Subtype.ext ht3
            change QuotientGroup.mk (⟨t₃, hab.2.choose_spec.1⟩ : T) =
              QuotientGroup.mk (⟨t₁, ha.2.choose_spec.1⟩ : T) *
              QuotientGroup.mk (⟨t₂, hb.2.choose_spec.1⟩ : T)
            rw [hteq, QuotientGroup.mk_mul] }
      have hsurj : Function.Surjective φ := fun q ↦ by
        induction q using QuotientGroup.induction_on with | H t =>
        let b : B := ⟨t.1, 1, U.one_mem, t.1, t.2, (one_mul t.1).symm⟩
        refine ⟨b, ?_⟩
        have hb := b.2.choose_spec
        set uB : G := b.2.choose
        set tB : G := hb.2.choose
        have hbeq : t.1 = uB * tB := hb.2.choose_spec.2
        have hmem : uB ∈ U ⊓ T := by
          refine ⟨hb.1, ?_⟩
          have heq : uB = t.1 * tB⁻¹ := by
            calc uB = (uB * tB) * tB⁻¹ := by group
              _ = t.1 * tB⁻¹ := by rw [← hbeq]
          rw [heq]; exact T.mul_mem t.2 (T.inv_mem hb.2.choose_spec.1)
        rw [hUT_disj, Subgroup.mem_bot] at hmem
        have ht : tB = t.1 := by
          rw [hmem, one_mul] at hbeq; exact hbeq.symm
        change QuotientGroup.mk (⟨tB, hb.2.choose_spec.1⟩ : T) = QuotientGroup.mk t
        congr 1; exact Subtype.ext ht
      have hker : φ.ker = UC := by
        ext b
        rw [MonoidHom.mem_ker]
        have hb := b.2.choose_spec
        change QuotientGroup.mk (⟨hb.2.choose, hb.2.choose_spec.1⟩ : T) = 1 ↔ b ∈ UC
        rw [QuotientGroup.eq_one_iff]
        constructor
        · intro htC
          exact ⟨⟨b.2.choose, b.2.choose, hb.1, 1, T.one_mem, (mul_one _).symm⟩, hb.1,
            ⟨hb.2.choose, 1, U.one_mem, hb.2.choose, hb.2.choose_spec.1, (one_mul _).symm⟩,
            ⟨⟨⟨hb.2.choose, hb.2.choose_spec.1⟩, htC⟩, rfl⟩,
            Subtype.ext hb.2.choose_spec.2⟩
        · rintro ⟨u, hu, c, ⟨tC, htC⟩, hb_eq⟩
          set uB : G := b.2.choose
          set tB : G := hb.2.choose
          have hbeq : u.1 * tC.1.1 = uB * tB := by
            have h1 : b.1 = uB * tB := hb.2.choose_spec.2
            have h2 : b.1 = u.1 * c.1 := congrArg Subtype.val hb_eq
            calc u.1 * tC.1.1 = u.1 * c.1 := by rw [htC]
              _ = b.1 := h2.symm
              _ = uB * tB := h1
          have hmem : u.1⁻¹ * uB ∈ U ⊓ T := by
            refine ⟨U.mul_mem (U.inv_mem hu) hb.1, ?_⟩
            have heq : u.1⁻¹ * uB = tC.1.1 * tB⁻¹ := by
              calc u.1⁻¹ * uB
                  = u.1⁻¹ * (uB * tB) * tB⁻¹ := by group
                _ = u.1⁻¹ * (u.1 * tC.1.1) * tB⁻¹ := by rw [← hbeq]
                _ = tC.1.1 * tB⁻¹ := by group
            rw [heq]; exact T.mul_mem tC.1.2 (T.inv_mem hb.2.choose_spec.1)
          rw [hUT_disj, Subgroup.mem_bot] at hmem
          have hu_eq : uB = u.1 := (eq_of_inv_mul_eq_one hmem).symm
          have ht_eq : tB = tC.1.1 := by
            rw [hu_eq] at hbeq
            exact mul_left_cancel hbeq.symm
          have hteq : (⟨tB, hb.2.choose_spec.1⟩ : T) = tC.1 := Subtype.ext ht_eq
          exact hteq ▸ tC.2
      have e := QuotientGroup.quotientKerEquivOfSurjective φ hsurj
      rw [← hker, Subgroup.index_eq_card, Subgroup.index_eq_card, Nat.card_congr e.toEquiv]
    have hmul_idx : UC.index * (KB.subgroupOf UC).index = KB.index := by
      have hpos : 0 < Nat.card KB := Nat.card_pos
      apply Nat.eq_of_mul_eq_mul_left hpos
      have eKB : KB.subgroupOf UC ≃ KB :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun x ↦ ⟨⟨x.1, hKB_le_UC x.2⟩, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hsub := Subgroup.card_mul_index (KB.subgroupOf UC)
      rw [Nat.card_congr eKB] at hsub
      calc Nat.card KB * (UC.index * (KB.subgroupOf UC).index)
          = (Nat.card KB * (KB.subgroupOf UC).index) * UC.index := by ring
        _ = Nat.card UC * UC.index := by rw [hsub]
        _ = Nat.card B := Subgroup.card_mul_index UC
        _ = Nat.card KB * KB.index := (Subgroup.card_mul_index KB).symm
    have hsub_ge2 : 2 ≤ (KB.subgroupOf UC).index := by
      have hsub := Subgroup.card_mul_index (KB.subgroupOf UC)
      have eKB : KB.subgroupOf UC ≃ KB :=
        { toFun := fun x ↦ ⟨x.1.1, x.2⟩
          invFun := fun x ↦ ⟨⟨x.1, hKB_le_UC x.2⟩, x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr eKB] at hsub
      have hne0 : (KB.subgroupOf UC).index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
      have hne1 : (KB.subgroupOf UC).index ≠ 1 := fun h1 ↦ by rw [h1, mul_one] at hsub; omega
      omega
    have hCpos : 1 ≤ C.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
    rw [← hmul_idx, hUC_idx]
    nlinarith
  · -- Case 2: Pass to the quotient B' = B ⧸ CB where T' acts strictly freely on U'.
    push Not at hUC
    obtain ⟨u₀, hu₀UB, hu₀_not⟩ := hUC
    let q : B →* B ⧸ CB := QuotientGroup.mk' CB
    let U' : Subgroup (B ⧸ CB) := UB.map q
    let T' : Subgroup (B ⧸ CB) := TB.map q
    let K' : Subgroup (B ⧸ CB) := KB.map q
    have hU'_comm : ∀ a ∈ U', ∀ b ∈ U', a * b = b * a := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [← map_mul, ← map_mul]
      congr 1; exact Subtype.ext (hU_comm a.1 ha b.1 hb)
    have hUT'_top : ∀ x : B ⧸ CB, ∃ u ∈ U', ∃ t ∈ T', x = u * t := by
      intro x
      induction x using QuotientGroup.induction_on with | H b =>
      obtain ⟨u, hu, t, ht, hb⟩ := b.2
      refine ⟨q ⟨u, u, hu, 1, T.one_mem, (mul_one u).symm⟩,
        ⟨⟨u, u, hu, 1, T.one_mem, (mul_one u).symm⟩, hu, rfl⟩,
        q ⟨t, 1, U.one_mem, t, ht, (one_mul t).symm⟩,
        ⟨⟨t, 1, U.one_mem, t, ht, (one_mul t).symm⟩, ht, rfl⟩, ?_⟩
      rw [← map_mul]; congr 1; exact Subtype.ext hb
    have hT'_norm : ∀ t ∈ T', ∀ u ∈ U', t * u * t⁻¹ ∈ U' := by
      rintro _ ⟨t, ht, rfl⟩ _ ⟨u, hu, rfl⟩
      refine ⟨t * u * t⁻¹, hT_norm t.1 ht u.1 hu, ?_⟩
      simp [map_mul, map_inv]
    have hUT'_disj : U' ⊓ T' = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨⟨u, hu, rfl⟩, ⟨t, ht, hqt⟩⟩
      have hmem : t⁻¹ * u ∈ CB := QuotientGroup.eq.mp hqt
      rcases hmem with ⟨c, hc⟩
      have huT : u.1 ∈ U ⊓ T := by
        refine ⟨hu, ?_⟩
        have heq : u.1 = t.1 * c.1.1 := by
          change t.1⁻¹ * u.1 = c.1.1 at hc
          calc u.1 = t.1 * (t.1⁻¹ * u.1) := by group
            _ = t.1 * c.1.1 := by rw [hc]
        rw [heq]; exact T.mul_mem ht c.1.2
      rw [hUT_disj, Subgroup.mem_bot] at huT
      have hu1 : u = 1 := Subtype.ext huT
      simp [hu1]
    have hfree' : ∀ t ∈ T', ∀ u ∈ U', t * u * t⁻¹ = u → u ≠ 1 → t = 1 := by
      rintro _ ⟨t, ht, rfl⟩ _ ⟨u, hu, rfl⟩ hfix hu1
      have hcomm_CB : u⁻¹ * (t * u * t⁻¹) ∈ CB := by
        have hq : q (t * u * t⁻¹) = q u := by simpa [map_mul, map_inv] using hfix
        exact QuotientGroup.eq.mp hq.symm
      rcases hcomm_CB with ⟨c, hc⟩
      have hmem : u.1⁻¹ * (t.1 * u.1 * t.1⁻¹) ∈ U ⊓ T := by
        refine ⟨U.mul_mem (U.inv_mem hu) (hT_norm t.1 ht u.1 hu), ?_⟩
        change u.1⁻¹ * (t.1 * u.1 * t.1⁻¹) = c.1.1 at hc
        rw [hc]
        exact c.1.2
      rw [hUT_disj, Subgroup.mem_bot] at hmem
      have htu : t.1 * u.1 * t.1⁻¹ = u.1 := (eq_of_inv_mul_eq_one hmem).symm
      have hu_ne : u.1 ≠ 1 := fun h ↦ hu1 (by
        have : u = 1 := Subtype.ext h
        simp [this])
      have htC : (⟨t.1, ht⟩ : T) ∈ C := (hC ⟨t.1, ht⟩).mpr (hfree t.1 ht u.1 hu htu hu_ne)
      exact (QuotientGroup.eq_one_iff t).mpr ⟨⟨⟨t.1, ht⟩, htC⟩, rfl⟩
    have hK'_not_U' : ¬ U' ≤ K' := by
      intro hle
      obtain ⟨k, hkK, hqk⟩ := hle ⟨u₀, hu₀UB, rfl⟩
      have hmem : u₀⁻¹ * k ∈ CB := QuotientGroup.eq.mp hqk.symm
      exact hu₀_not (u₀⁻¹ * k) hmem (by simpa [mul_assoc] using hkK)
    have hbound := index_ge_of_strict_frobenius_subgroup U' T' hU'_comm hUT'_top hT'_norm
      hUT'_disj hfree' K' hK'_not_U'
    have hcard_T' : Nat.card T' = C.index := by
      let ψ : T →* T' :=
        { toFun := fun t ↦ ⟨q ⟨t.1, 1, U.one_mem, t.1, t.2, (one_mul t.1).symm⟩,
            ⟨⟨t.1, 1, U.one_mem, t.1, t.2, (one_mul t.1).symm⟩, t.2, rfl⟩⟩
          map_one' := by apply Subtype.ext; exact map_one q
          map_mul' := fun a b ↦ by
            apply Subtype.ext
            change q ⟨a.1 * b.1, _⟩ = q ⟨a.1, _⟩ * q ⟨b.1, _⟩
            rw [← map_mul]; rfl }
      have hsurj : Function.Surjective ψ := by
        rintro ⟨_, ⟨t, ht, rfl⟩⟩
        exact ⟨⟨t.1, ht⟩, Subtype.ext rfl⟩
      have hker : ψ.ker = C := by
        ext t
        rw [MonoidHom.mem_ker]
        constructor
        · intro h
          have h1 : q ⟨t.1, 1, U.one_mem, t.1, t.2, (one_mul t.1).symm⟩ = 1 :=
            congrArg Subtype.val h
          rcases (QuotientGroup.eq_one_iff _).mp h1 with ⟨c, hc⟩
          have : t = c.1 := Subtype.ext hc
          exact this ▸ c.2
        · intro htC
          apply Subtype.ext
          exact (QuotientGroup.eq_one_iff _).mpr ⟨⟨t, htC⟩, rfl⟩
      have e := QuotientGroup.quotientKerEquivOfSurjective ψ hsurj
      rw [← hker, Subgroup.index_eq_card, Nat.card_congr e.toEquiv]
    have hK'_le_KB : K'.index ≤ KB.index := by
      have hle : KB ≤ K'.comap q := Subgroup.le_comap_map q KB
      have hidx_eq : (K'.comap q).index = K'.index :=
        Subgroup.index_comap_of_surjective K' (QuotientGroup.mk'_surjective CB)
      rw [← hidx_eq]
      exact Subgroup.index_antitone hle
    rw [hcard_T'] at hbound
    exact hbound.trans hK'_le_KB

/-- Corollary of `index_ge_of_frobenius_action` for finite simple groups: if $U, T \le S$ satisfy
the Frobenius-action hypotheses in a finite simple group $S$, then $[T : C_T(U)] + 1 \le m(S)$. -/
theorem minimalProperIndex_ge_of_frobenius_action {S : Type*} [Group S] [Finite S]
    [IsSimpleGroup S] (U T : Subgroup S) (C : Subgroup T)
    (hC : ∀ t : T, t ∈ C ↔ ∀ u ∈ U, t.1 * u * t.1⁻¹ = u)
    (hU_nt : Nontrivial U)
    (hU_comm : ∀ a ∈ U, ∀ b ∈ U, a * b = b * a)
    (hT_comm : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a)
    (hT_norm : ∀ t ∈ T, ∀ u ∈ U, t * u * t⁻¹ ∈ U)
    (hUT_disj : U ⊓ T = ⊥)
    (hfree : ∀ t ∈ T, ∀ u ∈ U, t * u * t⁻¹ = u → u ≠ 1 → ∀ x ∈ U, t * x * t⁻¹ = x) :
    C.index + 1 ≤ Group.minimalProperIndex S := by
  have : Nontrivial S := IsSimpleGroup.toNontrivial
  obtain ⟨H, hHlt, hHidx⟩ := Group.exists_lt_top_index_eq_minimalProperIndex S
  -- Since S is simple and H < ⊤, the kernel of S acting on S ⧸ H is ⊥, so some conjugate of H
  -- does not contain the nontrivial subgroup U.
  have hex_conj : ∃ g : S, ¬ U ≤ H.map (MulAut.conj g).toMonoidHom := by
    by_contra hall; push Not at hall
    let φ : S →* Equiv.Perm (S ⧸ H) := MulAction.toPermHom S (S ⧸ H)
    have hU_ker : U ≤ φ.ker := by
      intro u hu
      rw [MonoidHom.mem_ker]
      ext q
      induction q using QuotientGroup.induction_on with | H g =>
      obtain ⟨h, hhH, hgh⟩ := hall g hu
      change g * h * g⁻¹ = u at hgh
      have hmem : g⁻¹ * (u * g) ∈ H := by
        have : g⁻¹ * (u * g) = h := by rw [← hgh]; group
        exact this ▸ hhH
      change (QuotientGroup.mk (u * g) : S ⧸ H) = QuotientGroup.mk g
      exact QuotientGroup.eq.mpr (by simpa [mul_assoc] using H.inv_mem hmem)
    have hker_le : φ.ker ≤ H := by
      intro g hg
      have hact : g • (QuotientGroup.mk (1 : S) : S ⧸ H) = QuotientGroup.mk (1 : S) := by
        have := DFunLike.congr_fun (MonoidHom.mem_ker.mp hg) (QuotientGroup.mk (1 : S))
        simpa [φ] using this
      have hmk : (QuotientGroup.mk g : S ⧸ H) = QuotientGroup.mk (1 : S) := by
        simpa using hact
      simpa using QuotientGroup.eq.mp hmk.symm
    have hker : φ.ker = ⊥ :=
      (IsSimpleGroup.eq_bot_or_eq_top_of_normal φ.ker).resolve_right fun htop ↦
        hHlt.ne (top_unique (htop ▸ hker_le))
    rw [hker, le_bot_iff] at hU_ker
    obtain ⟨⟨u, hu⟩, hne⟩ := exists_ne (1 : U)
    exact hne (Subtype.ext (Subgroup.mem_bot.mp (hU_ker ▸ hu)))
  obtain ⟨g, hg⟩ := hex_conj
  have hbound := index_ge_of_frobenius_action U T C hC hU_comm hT_comm hT_norm hUT_disj hfree
    (H.map (MulAut.conj g).toMonoidHom) hg
  have hidx_conj : (H.map (MulAut.conj g).toMonoidHom).index = H.index := by
    have hsurj : Function.Surjective (MulAut.conj g).toMonoidHom := (MulAut.conj g).surjective
    have hinj : Function.Injective (MulAut.conj g).toMonoidHom := (MulAut.conj g).injective
    rw [← Subgroup.index_comap_of_surjective (f := (MulAut.conj g).toMonoidHom) _ hsurj,
      Subgroup.comap_map_eq_self_of_injective hinj]
  rw [hidx_conj, hHidx] at hbound
  exact hbound

end FrobeniusActionBound

/-! ### 3. Master $\mathrm{SL}_2$-Minimal-Index Theorem -/

section SL2MinimalIndex

private lemma exists_unit_sq_ne_one {F : Type*} [Field F] [Fintype F]
    (hF : 4 ≤ Fintype.card F) : ∃ u : Fˣ, u ^ 2 ≠ 1 := by
  classical
  by_contra hall; push Not at hall
  have hcard : Fintype.card Fˣ ≤ 2 := by
    have hsub : (Finset.univ : Finset Fˣ) ⊆ {1, -1} := by
      intro u _
      have hsq : (u : F) * (u : F) = 1 := by
        have := congrArg Units.val (hall u)
        simpa [sq] using this
      rcases mul_self_eq_one_iff.mp hsq with h | h
      · have hu1 : u = 1 := Units.ext h
        simp [hu1]
      · have hu1 : u = -1 := Units.ext h
        simp [hu1]
    calc Fintype.card Fˣ = (Finset.univ : Finset Fˣ).card := rfl
      _ ≤ ({1, -1} : Finset Fˣ).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  have hu_card := Fintype.card_units (α := F)
  omega

private lemma sl2_conj_upper_transvection {F : Type*} [Field F] (u : Fˣ) (t : F) :
    Matrix.SpecialLinearGroup.diag2nUnit (by decide : (0 : Fin 2) ≠ 1) u *
      Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) t *
      (Matrix.SpecialLinearGroup.diag2nUnit (by decide : (0 : Fin 2) ≠ 1) u)⁻¹ =
      Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) ((u : F) ^ 2 * t) := by
  rw [Matrix.SpecialLinearGroup.diag2nUnit_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.diag2nUnit_coe,
      Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_apply,
      Fin.sum_univ_two, sq]
  ring

private lemma sl2_upper_ker_trivial {F S : Type*} [Field F] [Finite F] [Group S]
    (φ : Matrix.SpecialLinearGroup (Fin 2) F →* S)
    (h1 : φ (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) 1) ≠ 1)
    {t : F} (ht : φ (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) t) = 1) :
    t = 0 := by
  by_contra ht0
  have hsq : ∀ v : F,
      φ (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) (v ^ 2 * t)) = 1 := by
    intro v
    by_cases hv : v = 0
    · subst hv
      simp
    · let u : Fˣ := Units.mk0 v hv
      have hconj := congrArg φ (sl2_conj_upper_transvection u t)
      rw [map_mul, map_mul, map_inv, ht, mul_one, mul_inv_cancel] at hconj
      exact hconj.symm
  have hscale : ∀ a : F,
      φ (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) (a * t)) = 1 := by
    by_cases h2 : (2 : F) = 0
    · have hsq_inj : Function.Injective (fun x : F ↦ x ^ 2) := fun x y hxy ↦ by
        dsimp only at hxy
        have hsub : (x - y) ^ 2 = 0 := by
          have : (x - y) ^ 2 = x ^ 2 - 2 * x * y + y ^ 2 := by ring
          rw [this, h2, zero_mul, zero_mul, sub_zero, hxy]
          have : y ^ 2 + y ^ 2 = 2 * y ^ 2 := by ring
          rw [this, h2, zero_mul]
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsub)
      have hsq_surj := Finite.injective_iff_surjective.mp hsq_inj
      intro a
      obtain ⟨v, rfl⟩ := hsq_surj a
      exact hsq v
    · intro a
      let x : F := (a + 1) * (2 : F)⁻¹
      let y : F := (a - 1) * (2 : F)⁻¹
      have ha : a = x ^ 2 - y ^ 2 := by
        dsimp only [x, y]
        field_simp [h2]
        ring
      rw [ha, sub_mul, sub_eq_add_neg, Matrix.SpecialLinearGroup.transvection_add,
        ← Matrix.SpecialLinearGroup.transvection_inv, map_mul, map_inv, hsq x, hsq y]
      simp
  have h1' := hscale t⁻¹
  rw [inv_mul_cancel₀ ht0] at h1'
  exact h1 h1'

/-- **Master $\mathrm{SL}_2$-minimal-index bound**: if $F$ is a finite field with $|F| \ge 4$,
$S$ is a finite simple group, and $\varphi \colon \mathrm{SL}_2(F) \to S$ is a group homomorphism
with $\varphi\bigl(\begin{smallmatrix} 1 & 1 \\ 0 & 1 \end{smallmatrix}\bigr) \ne 1$, then
$|F| + 1 \le 2 m(S)$, and if $\mathrm{char}(F) = 2$ then $|F| \le m(S)$. -/
theorem minimalProperIndex_ge_of_sl2_hom {F S : Type*} [Field F] [Fintype F]
    [Group S] [Finite S] [IsSimpleGroup S] (hF : 4 ≤ Fintype.card F)
    (φ : Matrix.SpecialLinearGroup (Fin 2) F →* S)
    (h1 : φ (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) 1) ≠ 1) :
    (Fintype.card F + 1 ≤ 2 * Group.minimalProperIndex S) ∧
      (CharP F 2 → Fintype.card F ≤ Group.minimalProperIndex S) := by
  classical
  let x₀₁ : F → Matrix.SpecialLinearGroup (Fin 2) F :=
    Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1)
  let h₀ : Fˣ → Matrix.SpecialLinearGroup (Fin 2) F :=
    Matrix.SpecialLinearGroup.diag2nUnit (by decide : (0 : Fin 2) ≠ 1)
  let fU : Multiplicative F →* S :=
    { toFun := fun t ↦ φ (x₀₁ (Multiplicative.toAdd t))
      map_one' := by simp [x₀₁]
      map_mul' := fun a b ↦ by
        change φ (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1)
          (Multiplicative.toAdd a + Multiplicative.toAdd b)) = _
        rw [Matrix.SpecialLinearGroup.transvection_add, map_mul] }
  let fT : Fˣ →* S :=
    { toFun := fun u ↦ φ (h₀ u)
      map_one' := by simp [h₀, Matrix.SpecialLinearGroup.diag2nUnit_one]
      map_mul' := fun a b ↦ by
        have hm : h₀ (a * b) = h₀ a * h₀ b := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [h₀, Matrix.SpecialLinearGroup.coe_mul,
              Matrix.SpecialLinearGroup.diag2nUnit_coe, Matrix.mul_apply, Fin.sum_univ_two,
              mul_comm]
        rw [hm, map_mul] }
  let U : Subgroup S := fU.range
  let T : Subgroup S := fT.range
  have hfU_inj : Function.Injective fU := fun a b hab ↦ by
    have hdiff : fU (a * b⁻¹) = 1 := by rw [map_mul, map_inv, hab, mul_inv_cancel]
    have h0 := sl2_upper_ker_trivial φ h1 hdiff
    rw [toAdd_mul, toAdd_inv, ← sub_eq_add_neg] at h0
    exact Multiplicative.toAdd.injective (sub_eq_zero.mp h0)
  have hU_nt : Nontrivial U := ⟨⟨φ (x₀₁ 1), ⟨Multiplicative.ofAdd 1, rfl⟩⟩, 1,
    fun h ↦ h1 (congrArg Subtype.val h)⟩
  have hU_comm : ∀ a ∈ U, ∀ b ∈ U, a * b = b * a := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  have hT_comm : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  have hconj : ∀ (u : Fˣ) (t : F),
      fT u * fU (Multiplicative.ofAdd t) * (fT u)⁻¹ =
        fU (Multiplicative.ofAdd ((u : F) ^ 2 * t)) := by
    intro u t
    change φ (h₀ u) * φ (x₀₁ t) * (φ (h₀ u))⁻¹ = φ (x₀₁ ((u : F) ^ 2 * t))
    rw [← map_inv, ← map_mul, ← map_mul, sl2_conj_upper_transvection]
  have hT_norm : ∀ t ∈ T, ∀ u ∈ U, t * u * t⁻¹ ∈ U := by
    rintro _ ⟨u, rfl⟩ _ ⟨t, rfl⟩
    exact ⟨Multiplicative.ofAdd ((u : F) ^ 2 * Multiplicative.toAdd t),
      (hconj u (Multiplicative.toAdd t)).symm⟩
  obtain ⟨u₀, hu₀⟩ := exists_unit_sq_ne_one hF
  have hu₀_val : (u₀ : F) ^ 2 ≠ 1 := fun h ↦ hu₀ (Units.ext (by simpa using h))
  have hUT_disj : U ⊓ T = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨⟨t, rfl⟩, ⟨v, hv⟩⟩
    have hcomm : fT u₀ * fU t * (fT u₀)⁻¹ = fU t := by
      rw [← hv, hT_comm (fT u₀) ⟨u₀, rfl⟩ (fT v) ⟨v, rfl⟩]; group
    rw [show t = Multiplicative.ofAdd (Multiplicative.toAdd t) from rfl, hconj] at hcomm
    have heq := hfU_inj hcomm
    have ht0 : Multiplicative.toAdd t = 0 := by
      have hmul : ((u₀ : F) ^ 2 - 1) * Multiplicative.toAdd t = 0 := by
        have h : (u₀ : F) ^ 2 * Multiplicative.toAdd t = Multiplicative.toAdd t := heq
        linear_combination h
      exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hu₀_val)
    have ht1 : t = 1 := Multiplicative.toAdd.injective ht0
    simp [ht1]
  have hfree : ∀ t ∈ T, ∀ u ∈ U, t * u * t⁻¹ = u → u ≠ 1 → ∀ x ∈ U, t * x * t⁻¹ = x := by
    rintro _ ⟨u, rfl⟩ _ ⟨t, rfl⟩ hfix ht1 _ ⟨s, rfl⟩
    have h1' : fU (Multiplicative.ofAdd ((u : F) ^ 2 * Multiplicative.toAdd t)) = fU t := by
      rw [← hconj]; exact hfix
    have heq := hfU_inj h1'
    have ht0 : Multiplicative.toAdd t ≠ 0 := fun h ↦ ht1 (by
      have : t = 1 := Multiplicative.toAdd.injective h
      simp [this])
    have hu2 : (u : F) ^ 2 = 1 := by
      have hmul : ((u : F) ^ 2 - 1) * Multiplicative.toAdd t = 0 := by
        have h : (u : F) ^ 2 * Multiplicative.toAdd t = Multiplicative.toAdd t := heq
        linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right ht0)
    rw [show s = Multiplicative.ofAdd (Multiplicative.toAdd s) from rfl, hconj, hu2, one_mul]
  let C : Subgroup T :=
    { carrier := {t | ∀ u ∈ U, t.1 * u * t.1⁻¹ = u}
      one_mem' := fun u _ ↦ by simp
      mul_mem' := fun {a b} ha hb u hu ↦ by
        change a.1 * b.1 * u * (a.1 * b.1)⁻¹ = u
        calc a.1 * b.1 * u * (a.1 * b.1)⁻¹ = a.1 * (b.1 * u * b.1⁻¹) * a.1⁻¹ := by group
          _ = a.1 * u * a.1⁻¹ := by rw [hb u hu]
          _ = u := ha u hu
      inv_mem' := fun {a} ha u hu ↦ by
        change a.1⁻¹ * u * (a.1⁻¹)⁻¹ = u
        calc a.1⁻¹ * u * (a.1⁻¹)⁻¹ = a.1⁻¹ * (a.1 * u * a.1⁻¹) * a.1 := by rw [ha u hu, inv_inv]
          _ = u := by group }
  have hbound : C.index + 1 ≤ Group.minimalProperIndex S :=
    minimalProperIndex_ge_of_frobenius_action U T C (fun _ ↦ Iff.rfl)
      hU_nt hU_comm hT_comm hT_norm hUT_disj hfree
  have : C.Normal := ⟨fun c hc t u hu ↦ by
    have hct : t.1 * c.1 * t.1⁻¹ = c.1 := by
      have h := hT_comm t.1 t.2 c.1 c.2
      calc t.1 * c.1 * t.1⁻¹ = c.1 * t.1 * t.1⁻¹ := by rw [h]
        _ = c.1 := by group
    change (t.1 * c.1 * t.1⁻¹) * u * (t.1 * c.1 * t.1⁻¹)⁻¹ = u
    rw [hct]; exact hc u hu⟩
  let g : Fˣ →* T ⧸ C := (QuotientGroup.mk' C).comp fT.rangeRestrict
  have hg_surj : Function.Surjective g := fun q ↦ by
    induction q using QuotientGroup.induction_on with | H t =>
    obtain ⟨u, hu⟩ := t.2
    exact ⟨u, by
      change QuotientGroup.mk ⟨fT u, ⟨u, rfl⟩⟩ = QuotientGroup.mk t
      congr 1; exact Subtype.ext hu⟩
  have hg_ker : ∀ u : Fˣ, u ∈ g.ker ↔ u ^ 2 = 1 := fun u ↦ by
    rw [MonoidHom.mem_ker]
    change QuotientGroup.mk (⟨fT u, ⟨u, rfl⟩⟩ : T) = 1 ↔ u ^ 2 = 1
    rw [QuotientGroup.eq_one_iff]
    constructor
    · intro huC
      have hfix := huC (fU (Multiplicative.ofAdd 1)) ⟨Multiplicative.ofAdd 1, rfl⟩
      rw [hconj, mul_one] at hfix
      have hval := hfU_inj hfix
      exact Units.ext (by simpa using hval)
    · intro hu2 x hx
      obtain ⟨s, rfl⟩ := hx
      have hval : (u : F) ^ 2 = 1 := by simpa using congrArg Units.val hu2
      change fT u * fU s * (fT u)⁻¹ = fU s
      rw [show s = Multiplicative.ofAdd (Multiplicative.toAdd s) from rfl, hconj, hval, one_mul]
  have hker_card_le2 : Nat.card g.ker ≤ 2 := by
    have hsub : ∀ x : g.ker, x.1 ∈ ({1, -1} : Finset Fˣ) := fun x ↦ by
      have hsq : (x.1 : F) * (x.1 : F) = 1 := by
        simpa [sq] using congrArg Units.val ((hg_ker x.1).mp x.2)
      rcases mul_self_eq_one_iff.mp hsq with h | h
      · have : x.1 = 1 := Units.ext h; simp [this]
      · have : x.1 = -1 := Units.ext h; simp [this]
    have hinj : Function.Injective (fun x : g.ker ↦ (⟨x.1, hsub x⟩ : ({1, -1} : Finset Fˣ))) :=
      fun _ _ h ↦ Subtype.ext (congrArg (fun z : ({1, -1} : Finset Fˣ) ↦ z.1) h)
    calc Nat.card g.ker ≤ Nat.card ({1, -1} : Finset Fˣ) := Nat.card_le_card_of_injective _ hinj
      _ = ({1, -1} : Finset Fˣ).card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
      _ ≤ 2 := Finset.card_le_two
  have hidx_mul : Nat.card g.ker * C.index = Fintype.card F - 1 := by
    have e := QuotientGroup.quotientKerEquivOfSurjective g hg_surj
    have hq := Subgroup.card_mul_index g.ker
    rw [Subgroup.index_eq_card, Nat.card_congr e.toEquiv, ← Subgroup.index_eq_card,
      Nat.card_eq_fintype_card (α := Fˣ), Fintype.card_units] at hq
    exact hq
  refine ⟨?_, fun hchar2 ↦ ?_⟩
  · have : Fintype.card F - 1 ≤ 2 * C.index := by
      rw [← hidx_mul]
      exact Nat.mul_le_mul_right C.index hker_card_le2
    omega
  · have hker_card_eq1 : Nat.card g.ker = 1 := by
      have hsub : Subsingleton g.ker := ⟨fun a b ↦ by
        have ha : a.1 ^ 2 = 1 := (hg_ker a.1).mp a.2
        have hb : b.1 ^ 2 = 1 := (hg_ker b.1).mp b.2
        have h2 : (2 : F) = 0 := by exact_mod_cast CharP.cast_eq_zero F 2
        have hsq1 : ∀ u : Fˣ, u ^ 2 = 1 → u = 1 := fun u hu ↦ by
          have h0 : ((u : F) - 1) ^ 2 = 0 := by
            have : ((u : F) - 1) ^ 2 = (u : F) ^ 2 - 2 * (u : F) + 1 := by ring
            rw [this, h2, zero_mul, sub_zero]
            have hu1 : (u : F) ^ 2 = 1 := by simpa using congrArg Units.val hu
            rw [hu1]
            have : (1 : F) + 1 = 2 := by ring
            rw [this, h2]
          exact Units.ext (sub_eq_zero.mp (sq_eq_zero_iff.mp h0))
        exact Subtype.ext ((hsq1 a.1 ha).trans (hsq1 b.1 hb).symm)⟩
      exact Nat.card_unique
    rw [hker_card_eq1, one_mul] at hidx_mul
    omega

/-- Specialization of `minimalProperIndex_ge_of_sl2_hom` in characteristic $2$. -/
theorem minimalProperIndex_ge_of_sl2_hom_charTwo {F S : Type*} [Field F] [Fintype F]
    [CharP F 2] [Group S] [Finite S] [IsSimpleGroup S] (hF : 4 ≤ Fintype.card F)
    (φ : Matrix.SpecialLinearGroup (Fin 2) F →* S)
    (h1 : φ (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) 1) ≠ 1) :
    Fintype.card F ≤ Group.minimalProperIndex S :=
  (minimalProperIndex_ge_of_sl2_hom hF φ h1).2 inferInstance

/-- Descending `minimalProperIndex_ge_of_sl2_hom` across a `DerivedCentralQuotient` isomorphism:
any homomorphism $\varphi_0 \colon \mathrm{SL}_2(F) \to H$ into a group $H$ with
$H' / Z(H') \cong S$ that sends nonzero upper transvections to nontrivial elements of $H$ descends
to $\mathrm{SL}_2(F) \to S$ and yields $|F| + 1 \le 2 m(S)$ (and $|F| \le m(S)$ in char $2$). -/
theorem minimalProperIndex_ge_of_sl2_hom_derivedCentralQuotient {F H S : Type*} [Field F]
    [Fintype F] [Group H] [Group S] [Finite S] [IsSimpleGroup S]
    (hF : 4 ≤ Fintype.card F) (e : TauCeti.DerivedCentralQuotient H ≃* S)
    (φ₀ : Matrix.SpecialLinearGroup (Fin 2) F →* H)
    (hnt : ∀ t : F, t ≠ 0 →
      φ₀ (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) t) ≠ 1) :
    (Fintype.card F + 1 ≤ 2 * Group.minimalProperIndex S) ∧
      (CharP F 2 → Fintype.card F ≤ Group.minimalProperIndex S) := by
  have hperf : commutator (Matrix.SpecialLinearGroup (Fin 2) F) = ⊤ :=
    Matrix.SpecialLinearGroup.commutator_eq_top_of_four_le_natCard
      (by rwa [Nat.card_eq_fintype_card])
  have hmem_derived : ∀ A : Matrix.SpecialLinearGroup (Fin 2) F, φ₀ A ∈ commutator H := by
    intro A
    have hA : A ∈ commutator (Matrix.SpecialLinearGroup (Fin 2) F) := hperf ▸ Subgroup.mem_top A
    have hmap : φ₀ A ∈ (commutator (Matrix.SpecialLinearGroup (Fin 2) F)).map φ₀ := ⟨A, hA, rfl⟩
    rw [commutator_def, Subgroup.map_commutator] at hmap
    exact Subgroup.commutator_mono le_top le_top hmap
  let φ₁ : Matrix.SpecialLinearGroup (Fin 2) F →* commutator H :=
    φ₀.codRestrict _ hmem_derived
  let φ : Matrix.SpecialLinearGroup (Fin 2) F →* S :=
    e.toMonoidHom.comp ((QuotientGroup.mk' _).comp φ₁)
  have h1 : φ (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) 1) ≠ 1 := by
    intro h
    have hcent : φ₁ (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) 1) ∈
        Subgroup.center (commutator H) :=
      (QuotientGroup.eq_one_iff _).mp (e.injective (by simpa [φ] using h))
    obtain ⟨u₀, hu₀⟩ := exists_unit_sq_ne_one hF
    have hcomm := Subgroup.mem_center_iff.mp hcent
      (φ₁ (Matrix.SpecialLinearGroup.diag2nUnit (by decide : (0 : Fin 2) ≠ 1) u₀))
    have hconj : φ₁ (Matrix.SpecialLinearGroup.diag2nUnit (by decide : (0 : Fin 2) ≠ 1) u₀) *
        φ₁ (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) 1) *
        (φ₁ (Matrix.SpecialLinearGroup.diag2nUnit (by decide : (0 : Fin 2) ≠ 1) u₀))⁻¹ =
        φ₁ (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) 1) := by
      rw [hcomm]; group
    rw [← map_inv, ← map_mul, ← map_mul, sl2_conj_upper_transvection, mul_one] at hconj
    have hsub : Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1)
        ((u₀ : F) ^ 2 - 1) =
        Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) ((u₀ : F) ^ 2) *
        (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1) 1)⁻¹ := by
      rw [Matrix.SpecialLinearGroup.transvection_inv,
        ← Matrix.SpecialLinearGroup.transvection_add, sub_eq_add_neg]
    have hdiff : φ₁ (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1)
        ((u₀ : F) ^ 2 - 1)) = 1 := by
      rw [hsub, map_mul, map_inv, hconj, mul_inv_cancel]
    have hdiff0 : φ₀ (Matrix.SpecialLinearGroup.transvection (by decide : (0 : Fin 2) ≠ 1)
        ((u₀ : F) ^ 2 - 1)) = 1 := congrArg Subtype.val hdiff
    have hne0 : (u₀ : F) ^ 2 - 1 ≠ 0 :=
      sub_ne_zero.mpr fun heq ↦ hu₀ (Units.ext (by simpa using heq))
    exact hnt _ hne0 hdiff0
  exact minimalProperIndex_ge_of_sl2_hom hF φ h1

end SL2MinimalIndex

end PaperLib.GroupTheory.FiniteSimpleGroup
