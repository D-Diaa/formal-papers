module

public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic

@[expose] public section

/-!
# Modular Curves, Cuspidal Divisors, Hecke Algebras, and the Eisenstein Ideal

This module develops algebraic foundations for the modular curves `X₀(N)` and `X₁(N)` and
the Jacobian `J₀(p)` at a prime level `p ≥ 5`:

1. **Congruence subgroups and cuspidal divisor order**: the inclusion `Γ₁(N) ≤ Γ₀(N)` and
   the arithmetic of the cuspidal divisor order `n = num((p - 1) / 12)`.
2. **Rational cuspidal subgroup**: the cyclic subgroup `C = ⟨(0) - (∞)⟩ ≅ ℤ/nℤ` of order `n`.
3. **Hecke algebras and the Eisenstein ideal**: commutative Hecke algebras `𝕋` equipped with
   Hecke operators `T_l` and Atkin-Lehner involution `w_p`, the Eisenstein ideal
   `I = ⟨w_p + 1, T_l - (l + 1)⟩`, the Eisenstein torsion submodule `M[I]`, and cyclicity of
   the Eisenstein quotient `𝕋 / I`.
4. **Eichler-Shimura relation**: the relation `T_l = Frob_l + Ver_l` and
   `Frob_l ∘ Ver_l = Ver_l ∘ Frob_l = [l]` on `J₀(p) mod l`, yielding the Frobenius quadratic
   identity, the Eisenstein factorization `(T_l - (l + 1)) ∘ Frob_l = (Frob_l - 1)(Frob_l - l)`,
   and Eisenstein annihilation of both constant (`Frob_l = 1`) and multiplicative (`Frob_l = l`)
   torsion points.
-/

namespace PaperLib.AlgebraicGeometry.EllipticCurve.MazurTorsion.ModularJacobian

/-! ### Section 1: Congruence Subgroups and Cuspidal Divisor Order -/

/-- The congruence subgroup `Γ₁(N)` is contained in `Γ₀(N)`. -/
theorem gamma1_le_gamma0 (N : ℕ) :
    CongruenceSubgroup.Gamma1 N ≤ CongruenceSubgroup.Gamma0 N
        := CongruenceSubgroup.Gamma1_in_Gamma0 N

/-- The order `n = num((p - 1) / 12) = (p - 1) / gcd(p - 1, 12)` of the rational cuspidal
divisor class `(0) - (∞)` in `J₀(p)(ℚ)`. -/
def cuspidalOrder (p : ℕ) : ℕ :=
  (p - 1) / Nat.gcd (p - 1) 12

/-- Multiplying `cuspidalOrder p` by `gcd(p - 1, 12)` recovers `p - 1`. -/
theorem cuspidalOrder_mul_gcd (p : ℕ) :
    cuspidalOrder p * Nat.gcd (p - 1) 12 = p - 1 := Nat.div_mul_cancel (Nat.gcd_dvd_left (p - 1) 12)

/-- For `p ≥ 1`, `cuspidalOrder p` equals the numerator of the reduced fraction `(p - 1) / 12`. -/
theorem cuspidalOrder_eq_rat_num (p : ℕ) (hp : 1 ≤ p) :
    (cuspidalOrder p : ℤ) = (((p : ℚ) - 1) / 12).num := by
  have hg : 0 < Nat.gcd (p - 1) 12 := Nat.gcd_pos_of_pos_right (p - 1) (by omega)
  have hbg : 12 / Nat.gcd (p - 1) 12 * Nat.gcd (p - 1) 12 = 12 :=
    Nat.div_mul_cancel (Nat.gcd_dvd_right (p - 1) 12)
  have hb : 12 / Nat.gcd (p - 1) 12 ≠ 0 := by
    intro h
    rw [h, zero_mul] at hbg
    omega
  have hcop : (cuspidalOrder p : ℤ).natAbs.Coprime (12 / Nat.gcd (p - 1) 12) := by
    rw [Int.natAbs_natCast]
    exact Nat.coprime_div_gcd_div_gcd hg
  let q : ℚ := ⟨(cuspidalOrder p : ℤ), 12 / Nat.gcd (p - 1) 12, hb, hcop⟩
  have hq : ((p : ℚ) - 1) / 12 = q := by
    rw [← Rat.num_div_den q]
    change ((p : ℚ) - 1) / 12 =
      ((cuspidalOrder p : ℤ) : ℚ) / ((12 / Nat.gcd (p - 1) 12 : ℕ) : ℚ)
    rw [Int.cast_natCast]
    have hbQ : ((12 / Nat.gcd (p - 1) 12 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
    rw [div_eq_div_iff (by norm_num) hbQ]
    have hsub : (p : ℚ) - 1 = ((p - 1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub hp, Nat.cast_one]
    rw [hsub]
    have hnat : (p - 1) * (12 / Nat.gcd (p - 1) 12) = cuspidalOrder p * 12 := by
      calc (p - 1) * (12 / Nat.gcd (p - 1) 12)
          = cuspidalOrder p * Nat.gcd (p - 1) 12 * (12 / Nat.gcd (p - 1) 12) := by
            rw [cuspidalOrder_mul_gcd]
        _ = cuspidalOrder p * (12 / Nat.gcd (p - 1) 12 * Nat.gcd (p - 1) 12) := by
            ring
        _ = cuspidalOrder p * 12 := by
            rw [hbg]
    exact_mod_cast hnat
  rw [hq]

/-- For `p ≥ 2`, the cuspidal divisor order `cuspidalOrder p` is strictly positive. -/
theorem cuspidalOrder_pos (p : ℕ) (hp : 2 ≤ p) : 0 < cuspidalOrder p := by
  unfold cuspidalOrder
  exact Nat.div_pos (Nat.gcd_le_left 12 (by omega)) (Nat.gcd_pos_of_pos_left 12 (by omega))

/-- Explicit formula for `cuspidalOrder p` according to the residue class of a prime `p ≥ 5`
modulo `12`. -/
theorem cuspidalOrder_prime_mod_twelve (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    (p % 12 = 1 ∧ cuspidalOrder p = (p - 1) / 12) ∨
    (p % 12 = 5 ∧ cuspidalOrder p = (p - 1) / 4) ∨
    (p % 12 = 7 ∧ cuspidalOrder p = (p - 1) / 6) ∨
    (p % 12 = 11 ∧ cuspidalOrder p = (p - 1) / 2) := by
  have h2 : p % 2 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
  have hmod : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by omega
  rcases hmod with h | h | h | h
  · left
    refine ⟨h, ?_⟩
    have hm : (p - 1) % 12 = 0 := by omega
    rw [cuspidalOrder, Nat.gcd_comm, Nat.gcd_rec, hm]
    rfl
  · right; left
    refine ⟨h, ?_⟩
    have hm : (p - 1) % 12 = 4 := by omega
    rw [cuspidalOrder, Nat.gcd_comm, Nat.gcd_rec, hm]
    rfl
  · right; right; left
    refine ⟨h, ?_⟩
    have hm : (p - 1) % 12 = 6 := by omega
    rw [cuspidalOrder, Nat.gcd_comm, Nat.gcd_rec, hm]
    rfl
  · right; right; right
    refine ⟨h, ?_⟩
    have hm : (p - 1) % 12 = 10 := by omega
    rw [cuspidalOrder, Nat.gcd_comm, Nat.gcd_rec, hm]
    rfl

/-- For a prime `p ≥ 5`, the cuspidal subgroup of `J₀(p)(ℚ)` is trivial (`cuspidalOrder p = 1`)
if and only if `p ∈ {5, 7, 13}`. -/
theorem cuspidalOrder_eq_one_iff_prime (p : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) :
    cuspidalOrder p = 1 ↔ p = 5 ∨ p = 7 ∨ p = 13 := by
  rcases cuspidalOrder_prime_mod_twelve p hp hp5 with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · rw [h2]
    omega

/-! ### Section 2: The Rational Cuspidal Subgroup `C = ⟨(0) - (∞)⟩` -/

/-- The rational cuspidal subgroup `C = ⟨(0) - (∞)⟩ ⊆ J₀(p)(ℚ)`, isomorphic to
`ℤ / cuspidalOrder(p) ℤ`. -/
abbrev CuspidalSubgroup (p : ℕ) : Type :=
  ZMod (cuspidalOrder p)

/-- The canonical generator `[(0) - (∞)]` of the rational cuspidal subgroup `C`. -/
def cuspidalGenerator (p : ℕ) : CuspidalSubgroup p :=
  1

/-- The cuspidal generator `[(0) - (∞)]` has additive order `cuspidalOrder p`. -/
theorem addOrderOf_cuspidalGenerator (p : ℕ) :
    addOrderOf (cuspidalGenerator p) = cuspidalOrder p :=
  ZMod.addOrderOf_one (cuspidalOrder p)

/-- The cardinality of the rational cuspidal subgroup `C` is `cuspidalOrder p`. -/
theorem natCard_cuspidalSubgroup (p : ℕ) :
    Nat.card (CuspidalSubgroup p) = cuspidalOrder p :=
  Nat.card_zmod (cuspidalOrder p)

/-- The rational cuspidal subgroup `C` is cyclically generated by `cuspidalGenerator p`. -/
theorem zmultiples_cuspidalGenerator (p : ℕ) :
    AddSubgroup.zmultiples (cuspidalGenerator p) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
  exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, by simp [cuspidalGenerator, zsmul_eq_mul]⟩

/-! ### Section 3: Hecke Algebra `𝕋` and the Eisenstein Ideal `I` -/

/-- An abstract Hecke algebra of prime level `p`, consisting of a commutative ring equipped with
Hecke operators `T_l` and an Atkin-Lehner involution `w_p` satisfying `w_p² = 1`. -/
structure HeckeAlgebra (p : ℕ) where
  /-- Underlying commutative ring of the Hecke algebra. -/
  carrier : Type*
  /-- Commutative ring structure on `carrier`. -/
  [commRing : CommRing carrier]
  /-- Hecke operator `T_l` indexed by `l : ℕ`. -/
  heckeOp : ℕ → carrier
  /-- Atkin-Lehner involution `w_p`. -/
  atkinLehner : carrier
  /-- The Atkin-Lehner operator is an involution: `w_p² = 1`. -/
  atkinLehner_sq : atkinLehner ^ 2 = 1

attribute [instance] HeckeAlgebra.commRing

/-- The Eisenstein specialization of the Hecke algebra at level `p` acting on the cuspidal
subgroup `C = ZMod (cuspidalOrder p)`, with `T_l = l + 1` and `w_p = -1`. -/
def eisensteinHeckeAlgebra (p : ℕ) : HeckeAlgebra p where
  carrier := CuspidalSubgroup p
  heckeOp l := ((l + 1 : ℕ) : CuspidalSubgroup p)
  atkinLehner := -1
  atkinLehner_sq := by ring

/-- The Eisenstein ideal `I ⊂ 𝕋`, generated by `w_p + 1` and `T_l - (l + 1)` for all primes
`l ≠ p`. -/
def eisensteinIdeal (p : ℕ) (H : HeckeAlgebra p) : Ideal H.carrier :=
  Ideal.span
    ({H.atkinLehner + 1} ∪
      {x : H.carrier | ∃ l : ℕ, l.Prime ∧ l ≠ p ∧ x = H.heckeOp l - ((l + 1 : ℕ) : H.carrier)})

/-- The Atkin-Lehner element `w_p + 1` belongs to the Eisenstein ideal. -/
theorem atkinLehner_add_one_mem_eisensteinIdeal (p : ℕ) (H : HeckeAlgebra p) :
    H.atkinLehner + 1 ∈ eisensteinIdeal p H := by
  exact Ideal.subset_span (Set.mem_union_left _ (Set.mem_singleton _))

/-- For every prime `l ≠ p`, the element `T_l - (l + 1)` belongs to the Eisenstein ideal. -/
theorem heckeOp_sub_mem_eisensteinIdeal (p : ℕ) (H : HeckeAlgebra p) (l : ℕ)
    (hl : l.Prime) (hlp : l ≠ p) :
    H.heckeOp l - ((l + 1 : ℕ) : H.carrier) ∈ eisensteinIdeal p H := by
  exact Ideal.subset_span (Or.inr ⟨l, hl, hlp, rfl⟩)

/-- In the Eisenstein specialization `eisensteinHeckeAlgebra p`, the Eisenstein ideal is zero. -/
theorem eisensteinIdeal_eisensteinHeckeAlgebra (p : ℕ) :
    eisensteinIdeal p (eisensteinHeckeAlgebra p) = ⊥ := by
  rw [eq_bot_iff, eisensteinIdeal, Ideal.span_le]
  rintro x (rfl | ⟨l, _, _, rfl⟩)
  · rw [SetLike.mem_coe, Ideal.mem_bot]
    exact neg_add_cancel (1 : CuspidalSubgroup p)
  · rw [SetLike.mem_coe, Ideal.mem_bot]
    exact sub_self ((l + 1 : ℕ) : CuspidalSubgroup p)

/-- The Eisenstein torsion submodule `M[I] = {x ∈ M | ∀ r ∈ I, r • x = 0}` of a `𝕋`-module `M`. -/
def eisensteinTorsion (p : ℕ) (H : HeckeAlgebra p) (M : Type*)
    [AddCommGroup M] [Module H.carrier M] : Submodule H.carrier M where
  carrier := {x : M | ∀ r ∈ eisensteinIdeal p H, r • x = 0}
  zero_mem' r _ := smul_zero r
  add_mem' hx hy r hr := by rw [smul_add, hx r hr, hy r hr, add_zero]
  smul_mem' c x hx r hr := by
    rw [smul_comm]
    exact hx r hr |> fun h => by rw [h, smul_zero]

/-- An element `x` of a `𝕋`-module `M` lies in the Eisenstein torsion submodule `M[I]` if and
only if `w_p • x = -x` and `T_l • x = (l + 1) • x` for every prime `l ≠ p`. -/
theorem mem_eisensteinTorsion_iff (p : ℕ) (H : HeckeAlgebra p) (M : Type*)
    [AddCommGroup M] [Module H.carrier M] (x : M) :
    x ∈ eisensteinTorsion p H M ↔
      H.atkinLehner • x = -x ∧
      ∀ l : ℕ, l.Prime → l ≠ p → H.heckeOp l • x = ((l + 1 : ℕ) : H.carrier) • x := by
  constructor
  · intro hx
    refine ⟨?_, ?_⟩
    · have h := hx _ (atkinLehner_add_one_mem_eisensteinIdeal p H)
      rw [add_smul, one_smul] at h
      exact eq_neg_of_add_eq_zero_left h
    · intro l hl hlp
      have h := hx _ (heckeOp_sub_mem_eisensteinIdeal p H l hl hlp)
      rw [sub_smul] at h
      exact sub_eq_zero.mp h
  · rintro ⟨hw, hT⟩ r hr
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hr
    · rintro y (rfl | ⟨l, hl, hlp, rfl⟩)
      · rw [add_smul, one_smul, hw, neg_add_cancel]
      · rw [sub_smul, hT l hl hlp, sub_self]
    · exact zero_smul _ x
    · intro y z _ _ hy hz
      rw [add_smul, hy, hz, add_zero]
    · intro c y _ hy
      rw [smul_assoc, hy, smul_zero]

/-- The entire rational cuspidal subgroup `C` (the underlying module of
`eisensteinHeckeAlgebra p`) is annihilated by the Eisenstein ideal. -/
theorem eisensteinTorsion_cuspidalSubgroup (p : ℕ) :
    eisensteinTorsion p (eisensteinHeckeAlgebra p) (eisensteinHeckeAlgebra p).carrier = ⊤ := by
  rw [eq_top_iff]
  intro x _ r hr
  rw [eisensteinIdeal_eisensteinHeckeAlgebra, Ideal.mem_bot] at hr
  rw [hr, zero_smul]

/-- If the Hecke algebra `𝕋` is generated as a ring by `w_p` and `T_l` (`l ≠ p` prime), then
the canonical homomorphism `ℤ →+* 𝕋 / I` into the Eisenstein quotient is surjective. -/
theorem intCast_surjective_eisensteinQuotient (p : ℕ) (H : HeckeAlgebra p)
    (hgen : Subring.closure
      ({H.atkinLehner} ∪ {x : H.carrier | ∃ l : ℕ, l.Prime ∧ l ≠ p ∧ x = H.heckeOp l}) = ⊤) :
    Function.Surjective (Int.castRingHom (H.carrier ⧸ eisensteinIdeal p H)) := by
  have hsub : Subring.closure
      ({H.atkinLehner} ∪ {x : H.carrier | ∃ l : ℕ, l.Prime ∧ l ≠ p ∧ x = H.heckeOp l}) ≤
      (Int.castRingHom (H.carrier ⧸ eisensteinIdeal p H)).range.comap
        (Ideal.Quotient.mk (eisensteinIdeal p H)) := by
    rw [Subring.closure_le]
    rintro x (rfl | ⟨l, hl, hlp, rfl⟩)
    · refine ⟨-1, ?_⟩
      have h0 : Ideal.Quotient.mk (eisensteinIdeal p H) (H.atkinLehner + 1) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (atkinLehner_add_one_mem_eisensteinIdeal p H)
      rw [map_add, map_one] at h0
      simp [eq_neg_of_add_eq_zero_left h0]
    · refine ⟨((l + 1 : ℕ) : ℤ), ?_⟩
      have h1 : Ideal.Quotient.mk (eisensteinIdeal p H) (H.heckeOp l) =
          Ideal.Quotient.mk (eisensteinIdeal p H) ((l + 1 : ℕ) : H.carrier) :=
        Ideal.Quotient.eq.mpr (heckeOp_sub_mem_eisensteinIdeal p H l hl hlp)
      rw [h1, map_natCast]
      simp
  intro q
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact hsub (hgen ▸ Subring.mem_top a)

/-! ### Section 4: The Eichler-Shimura Relation on `J₀(p) mod l` -/

/-- The Eichler-Shimura congruence relation at a prime `l` on an abelian group `A`
(modelling `J₀(p)` over `𝔽_l`), consisting of Frobenius, Verschiebung, and Hecke endomorphisms
satisfying `Frob ∘ Ver = Ver ∘ Frob = [l]` and `T_l = Frob + Ver`. -/
structure EichlerShimuraRelation (l : ℕ) (A : Type*) [AddCommGroup A] where
  /-- Frobenius endomorphism `Frob_l`. -/
  frob : A →+ A
  /-- Verschiebung endomorphism `Ver_l`. -/
  ver : A →+ A
  /-- Hecke endomorphism `T_l`. -/
  hecke : A →+ A
  /-- `Frob_l ∘ Ver_l = [l]`. -/
  frob_comp_ver : frob.comp ver = l • AddMonoidHom.id A
  /-- `Ver_l ∘ Frob_l = [l]`. -/
  ver_comp_frob : ver.comp frob = l • AddMonoidHom.id A
  /-- The Eichler-Shimura relation `T_l = Frob_l + Ver_l`. -/
  hecke_eq : hecke = frob + ver

/-- Constant (rational-point / `ℤ/nℤ`-type) Eichler-Shimura relation on any abelian group `A`,
with `Frob_l = id`, `Ver_l = [l]`, and `T_l = [l + 1]`. -/
def EichlerShimuraRelation.constant (l : ℕ) (A : Type*) [AddCommGroup A] :
    EichlerShimuraRelation l A where
  frob := AddMonoidHom.id A
  ver := l • AddMonoidHom.id A
  hecke := (l + 1) • AddMonoidHom.id A
  frob_comp_ver := by ext x; simp
  ver_comp_frob := by ext x; simp
  hecke_eq := by ext x; simp [add_smul, add_comm]

/-- Multiplicative (`μ_n`-type) Eichler-Shimura relation on any abelian group `A`,
with `Frob_l = [l]`, `Ver_l = id`, and `T_l = [l + 1]`. -/
def EichlerShimuraRelation.multiplicative (l : ℕ) (A : Type*) [AddCommGroup A] :
    EichlerShimuraRelation l A where
  frob := l • AddMonoidHom.id A
  ver := AddMonoidHom.id A
  hecke := (l + 1) • AddMonoidHom.id A
  frob_comp_ver := by ext x; simp
  ver_comp_frob := by ext x; simp
  hecke_eq := by ext x; simp [add_smul]

/-- Supersingular-type Eichler-Shimura relation on `ℤ × ℤ` with trace `T_l = 0` and
`Frob_l² = [-l]`, witnessing a non-Eisenstein solution of the Eichler-Shimura equations. -/
def EichlerShimuraRelation.supersingular (l : ℕ) : EichlerShimuraRelation l (ℤ × ℤ) where
  frob :=
    { toFun := fun v => (-(l : ℤ) * v.2, v.1)
      map_zero' := by simp
      map_add' := fun u v => Prod.ext (by dsimp; ring) rfl }
  ver :=
    { toFun := fun v => ((l : ℤ) * v.2, -v.1)
      map_zero' := by simp
      map_add' := fun u v => by ext <;> dsimp <;> ring }
  hecke := 0
  frob_comp_ver := by ext v <;> simp
  ver_comp_frob := by ext v <;> simp
  hecke_eq := by ext v <;> simp

/-- The Frobenius quadratic relation `Frob_l² - T_l ∘ Frob_l + [l] = 0` deduced from the
Eichler-Shimura relation. -/
theorem EichlerShimuraRelation.frob_quadratic {l : ℕ} {A : Type*} [AddCommGroup A]
    (E : EichlerShimuraRelation l A) (x : A) :
    E.frob (E.frob x) - E.hecke (E.frob x) + l • x = 0 := by
  have hv : E.ver (E.frob x) = l • x := by
    simpa using congrArg (fun f => f x) E.ver_comp_frob
  rw [E.hecke_eq, AddMonoidHom.add_apply, hv]
  abel

/-- The Eisenstein factorization `(T_l - (l + 1))(Frob_l x) = (Frob_l - 1)((Frob_l - l) x)`
deduced from the Eichler-Shimura relation. -/
theorem EichlerShimuraRelation.eisenstein_factorization {l : ℕ} {A : Type*} [AddCommGroup A]
    (E : EichlerShimuraRelation l A) (x : A) :
    E.hecke (E.frob x) - (l + 1) • E.frob x =
      E.frob (E.frob x - l • x) - (E.frob x - l • x) := by
  have hq : E.hecke (E.frob x) = E.frob (E.frob x) + l • x := by
    have h := E.frob_quadratic x
    rw [sub_add_eq_add_sub, sub_eq_zero] at h
    exact h.symm
  rw [hq, map_sub, map_nsmul, add_nsmul, one_nsmul]
  abel

/-- Any `Frob_l`-fixed point `x` (such as an `𝔽_l`-rational point of `J₀(p)`) satisfies
`T_l x = (l + 1) • x`. -/
theorem EichlerShimuraRelation.hecke_eq_of_frob_fixed {l : ℕ} {A : Type*} [AddCommGroup A]
    (E : EichlerShimuraRelation l A) (x : A) (hx : E.frob x = x) :
    E.hecke x = (l + 1) • x := by
  have hvf : E.ver (E.frob x) = l • x := by
    simpa using DFunLike.congr_fun E.ver_comp_frob x
  rw [hx] at hvf
  rw [E.hecke_eq, AddMonoidHom.add_apply, hx, hvf, add_smul, one_smul, add_comm]

/-- Any finite-order point `x` of order coprime to `l` on which `Frob_l` acts as multiplication
by `l` (a `μ_n`-type point) satisfies `T_l x = (l + 1) • x`. -/
theorem EichlerShimuraRelation.hecke_eq_of_frob_mul {l : ℕ} {A : Type*} [AddCommGroup A]
    (E : EichlerShimuraRelation l A) (x : A) (hx : E.frob x = l • x)
    (hcop : Nat.Coprime l (addOrderOf x)) (_hfin : 0 < addOrderOf x) :
    E.hecke x = (l + 1) • x := by
  set y : A := E.hecke x - (l + 1) • x
  have h1 : l • y = 0 := by
    have hfac := E.eisenstein_factorization x
    rw [hx, sub_self, map_zero, sub_zero, map_nsmul, smul_comm (l + 1) l x, ← smul_sub] at hfac
    exact hfac
  have h2 : addOrderOf x • y = 0 := by
    simp only [y, smul_sub, ← map_nsmul, smul_comm (addOrderOf x) (l + 1) x,
      addOrderOf_nsmul_eq_zero, map_zero, smul_zero, sub_self]
  have hbez :
      (1 : ℤ) = Nat.gcdA l (addOrderOf x) * l + Nat.gcdB l (addOrderOf x) * addOrderOf x := by
    simpa [hcop.gcd_eq_one, mul_comm] using Nat.gcd_eq_gcd_ab l (addOrderOf x)
  have hy0 : y = 0 := by
    calc
      y = (1 : ℤ) • y := (one_zsmul y).symm
      _ = (Nat.gcdA l (addOrderOf x) * l + Nat.gcdB l (addOrderOf x) * addOrderOf x) • y := by
        rw [← hbez]
      _ = Nat.gcdA l (addOrderOf x) • ((l : ℤ) • y) +
          Nat.gcdB l (addOrderOf x) • ((addOrderOf x : ℤ) • y) := by
        rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by
        rw [natCast_zsmul, natCast_zsmul, h1, h2, smul_zero, smul_zero, add_zero]
  exact sub_eq_zero.mp hy0

end PaperLib.AlgebraicGeometry.EllipticCurve.MazurTorsion.ModularJacobian
