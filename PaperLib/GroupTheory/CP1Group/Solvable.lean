module

public import PaperLib.GroupTheory.CP1Group.Frobenius
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Sylow

import PaperLib.GroupTheory.Finite.Fitting
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Module.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Classification of Solvable Non-Nilpotent $\mathrm{CP}_1$-Groups

A finite group $G$ is a *$\mathrm{CP}_1$-group* (`Group.IsCP1 G`) if every non-trivial element of
$G$ has prime order. While nilpotent $\mathrm{CP}_1$-groups are precisely the finite $p$-groups of
exponent dividing $p$, solvable non-nilpotent $\mathrm{CP}_1$-groups have a rigid Frobenius
structure established by Higman, Deaconescu, and Cheng–Deaconescu–Lang–Shi:

1. **Solvable non-nilpotent classification** (`Group.IsCP1.isSolvable_and_not_isNilpotent_iff`,
   `Group.isCP1_and_isSolvable_and_not_isNilpotent_iff`): a $\mathrm{CP}_1$-group $G$ is solvable
   and non-nilpotent if and only if $G$ is a Frobenius group $P \rtimes Q$ for distinct primes
   $p \neq q$, where the Frobenius kernel $P \in \mathrm{Syl}_p(G)$ has exponent $p$ and the
   Frobenius complement $Q \in \mathrm{Syl}_q(G)$ has order $q$.
2. **Domain witnesses**: $\mathrm{Sym}(3)$ ($p = 3, q = 2, |P| = 3$) and $A_4$
   ($p = 2, q = 3, |P| = 4$, non-cyclic elementary abelian Frobenius kernel $V_4$).

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Group.IsCP1.isSolvable_and_not_isNilpotent_iff`
- `Group.isCP1_and_isSolvable_and_not_isNilpotent_iff`
- `Group.isCP1_and_isSolvable_and_not_isNilpotent_perm_fin_three`
- `Group.isCP1_alternatingGroup_fin_four`
- `Group.isSolvable_and_not_isNilpotent_alternatingGroup_fin_four`

## References

- G. Higman, *Finite groups in which every element has prime power order*, J. London Math. Soc.
  **32** (1957), 335–342.
- M. Deaconescu, *Classification of finite groups with all elements of prime order*, Proc. Amer.
  Math. Soc. **106** (1989), 625–629.
- K. N. Cheng, M. Deaconescu, M.-L. Lang, and W. J. Shi, *Corrigendum and addendum to
  "Classification of finite groups with all elements of prime order"*, Proc. Amer. Math. Soc.
  **117** (1993), 1205–1207.
-/

public section

namespace Group

open scoped Pointwise

section FrobeniusClassification

private lemma coe_sup_eq_mul_of_left_normal {G : Type*} [Group G] (F Q : Subgroup G)
    [hF : F.Normal] : ((F ⊔ Q : Subgroup G) : Set G) = (F : Set G) * (Q : Set G) := by
  let FQ : Subgroup G :=
    { carrier := (F : Set G) * (Q : Set G)
      one_mem' := ⟨1, F.one_mem, 1, Q.one_mem, one_mul 1⟩
      mul_mem' := by
        rintro _ _ ⟨f₁, hf₁, q₁, hq₁, rfl⟩ ⟨f₂, hf₂, q₂, hq₂, rfl⟩
        refine ⟨f₁ * (q₁ * f₂ * q₁⁻¹), F.mul_mem hf₁ (hF.conj_mem f₂ hf₂ q₁),
          q₁ * q₂, Q.mul_mem hq₁ hq₂, ?_⟩
        group
      inv_mem' := by
        rintro _ ⟨f, hf, q, hq, rfl⟩
        refine ⟨q⁻¹ * f⁻¹ * q, ?_, q⁻¹, Q.inv_mem hq, by group⟩
        simpa [inv_inv] using hF.conj_mem f⁻¹ (F.inv_mem hf) q⁻¹ }
  apply Set.Subset.antisymm
  · have hle : F ⊔ Q ≤ FQ := sup_le
      (fun f hf ↦ ⟨f, hf, 1, Q.one_mem, mul_one f⟩)
      (fun q hq ↦ ⟨1, F.one_mem, q, hq, one_mul q⟩)
    exact hle
  · rintro _ ⟨f, hf, q, hq, rfl⟩
    exact (F ⊔ Q).mul_mem ((le_sup_left : F ≤ F ⊔ Q) hf) ((le_sup_right : Q ≤ F ⊔ Q) hq)

private def conjCenterAut {G : Type*} [Group G] (F : Subgroup G) [hF : F.Normal] :
    G →* MulAut (Subgroup.center F) where
  toFun g :=
    { toFun := fun v ↦
        ⟨⟨g * (v.1 : G) * g⁻¹, hF.conj_mem v.1.1 v.1.2 g⟩, by
          rw [Subgroup.mem_center_iff]
          intro y
          apply Subtype.ext
          have hy' : g⁻¹ * (y : G) * g ∈ F := by
            simpa [inv_inv] using hF.conj_mem y.1 y.2 g⁻¹
          have hcomm := Subgroup.mem_center_iff.mp v.2 ⟨g⁻¹ * (y : G) * g, hy'⟩
          have hcommG : (g⁻¹ * (y : G) * g) * (v.1 : G) = (v.1 : G) * (g⁻¹ * (y : G) * g) :=
            congrArg Subtype.val hcomm
          calc (y : G) * (g * (v.1 : G) * g⁻¹)
              = g * ((g⁻¹ * (y : G) * g) * (v.1 : G)) * g⁻¹ := by group
            _ = g * ((v.1 : G) * (g⁻¹ * (y : G) * g)) * g⁻¹ := by rw [hcommG]
            _ = (g * (v.1 : G) * g⁻¹) * (y : G) := by group⟩
      invFun := fun v ↦
        ⟨⟨g⁻¹ * (v.1 : G) * g, by simpa [inv_inv] using hF.conj_mem v.1.1 v.1.2 g⁻¹⟩, by
          rw [Subgroup.mem_center_iff]
          intro y
          apply Subtype.ext
          have hy' : g * (y : G) * g⁻¹ ∈ F := hF.conj_mem y.1 y.2 g
          have hcomm := Subgroup.mem_center_iff.mp v.2 ⟨g * (y : G) * g⁻¹, hy'⟩
          have hcommG : (g * (y : G) * g⁻¹) * (v.1 : G) = (v.1 : G) * (g * (y : G) * g⁻¹) :=
            congrArg Subtype.val hcomm
          calc (y : G) * (g⁻¹ * (v.1 : G) * g)
              = g⁻¹ * ((g * (y : G) * g⁻¹) * (v.1 : G)) * g := by group
            _ = g⁻¹ * ((v.1 : G) * (g * (y : G) * g⁻¹)) * g := by rw [hcommG]
            _ = (g⁻¹ * (v.1 : G) * g) * (y : G) := by group⟩
      left_inv := fun v ↦ by ext; group
      right_inv := fun v ↦ by ext; group
      map_mul' := fun v₁ v₂ ↦ by ext; simp [mul_assoc] }
  map_one' := by ext; simp
  map_mul' g₁ g₂ := by ext; simp [mul_assoc]

private lemma no_semilinear_eigenshift_endomorphisms {p q r : ℕ} [Fact p.Prime]
    (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q)
    {M : Type*} [AddCommGroup M] [Module (ZMod p) M] [Finite M] [Nontrivial M]
    (Y U : Module.End (ZMod p) M) (t : ZMod q)
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (htr : t ^ r = 1)
    (hYU : Y * U = U * Y ^ t.val) (hUr : U ^ r = 1)
    (hsumY : ∑ i ∈ Finset.range q, Y ^ i = 0)
    (hsumU : ∑ j ∈ Finset.range r, U ^ j = 0) :
    False := by
  have hp : p.Prime := Fact.out
  have : Fact q.Prime := ⟨hq⟩
  have : Fact r.Prime := ⟨hr⟩
  have : Fact (1 < q) := ⟨hq.one_lt⟩
  have : Module.Finite (ZMod p) M := Module.Finite.of_finite
  let d : ℕ := Module.finrank (ZMod p) M
  have hd_pos : 0 < d := Module.finrank_pos
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd_pos
  let b : Module.Basis (Fin d) (ZMod p) M := Module.finBasis (ZMod p) M
  let K := AlgebraicClosure (ZMod p)
  have hcharK : CharP K p :=
    charP_of_injective_algebraMap (RingHom.injective (algebraMap (ZMod p) K)) p
  let extEnd : Module.End (ZMod p) M →+* Module.End K (Fin d → K) :=
    Matrix.toLinAlgEquiv'.toRingHom.comp
      (((algebraMap (ZMod p) K).mapMatrix).comp
        (LinearMap.toMatrixAlgEquiv b).toRingHom)
  let YK : Module.End K (Fin d → K) := extEnd Y
  let UK : Module.End K (Fin d → K) := extEnd U
  have hYUK : YK * UK = UK * YK ^ t.val := by
    simpa [YK, UK] using congrArg extEnd hYU
  have hUKr : UK ^ r = 1 := by
    simpa [UK] using congrArg extEnd hUr
  have hsumYK : ∑ i ∈ Finset.range q, YK ^ i = 0 := by
    simpa [YK, map_sum, map_pow] using congrArg extEnd hsumY
  have hsumUK : ∑ j ∈ Finset.range r, UK ^ j = 0 := by
    simpa [UK, map_sum, map_pow] using congrArg extEnd hsumU
  obtain ⟨ζ, hζ_eig⟩ := Module.End.exists_eigenvalue YK
  obtain ⟨w, hw_mem, hw0⟩ :=
    (Submodule.ne_bot_iff _).mp (Module.End.hasEigenvalue_iff.mp hζ_eig)
  have hw_eig : YK w = ζ • w := Module.End.mem_eigenspace_iff.mp hw_mem
  have hYKw_pow : ∀ k : ℕ, (YK ^ k) w = (ζ ^ k) • w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc (YK ^ (k + 1)) w = YK ((YK ^ k) w) := by rw [pow_succ']; rfl
        _ = (ζ ^ (k + 1)) • w := by rw [ih, map_smul, hw_eig, smul_smul, ← pow_succ]
  have hgeom : ∑ i ∈ Finset.range q, ζ ^ i = 0 := by
    have h0 : (∑ i ∈ Finset.range q, YK ^ i) w = 0 := by rw [hsumYK]; rfl
    rw [LinearMap.sum_apply] at h0
    simp_rw [hYKw_pow, ← Finset.sum_smul] at h0
    exact (smul_eq_zero.mp h0).resolve_right hw0
  have hζq : ζ ^ q = 1 := by
    have hmul : (∑ i ∈ Finset.range q, ζ ^ i) * (ζ - 1) = ζ ^ q - 1 := geom_sum_mul ζ q
    rw [hgeom, zero_mul] at hmul
    exact sub_eq_zero.mp hmul.symm
  have hζ1 : ζ ≠ 1 := by
    intro h1
    subst h1
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hgeom
    have hdvd : p ∣ q := (CharP.cast_eq_zero_iff K p q).mp hgeom
    exact hpq ((Nat.dvd_prime hq).mp hdvd |>.resolve_left hp.ne_one)
  have hζ0 : ζ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hq.ne_zero] at hζq
    exact zero_ne_one hζq
  let uζ : Kˣ := Units.mk0 ζ hζ0
  have huζ_q : uζ ^ q = 1 := Units.ext (by simp [uζ, hζq])
  have huζ_1 : uζ ≠ 1 := fun h1 ↦ hζ1 (congrArg Units.val h1)
  have hord_uζ : orderOf uζ = q := orderOf_eq_prime huζ_q huζ_1
  let ut : (ZMod q)ˣ := Units.mk0 t ht0
  have hut_r : ut ^ r = 1 := Units.ext (by simpa [ut] using htr)
  have hut_1 : ut ≠ 1 := fun h1 ↦ ht1 (congrArg Units.val h1)
  have hord_ut : orderOf ut = r := orderOf_eq_prime hut_r hut_1
  have hζ_mod : ∀ m : ℕ, ζ ^ (m % q) = ζ ^ m := fun m ↦ by
    conv_rhs => rw [← Nat.div_add_mod m q, pow_add, pow_mul, hζq, one_pow, one_mul]
  have hstep_eig : ∀ {x : Fin d → K} {μ : K}, YK x = μ • x →
      YK (UK x) = (μ ^ t.val) • (UK x) := by
    intro x μ hx
    have hpow : ∀ k : ℕ, (YK ^ k) x = (μ ^ k) • x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc (YK ^ (k + 1)) x = YK ((YK ^ k) x) := by rw [pow_succ']; rfl
          _ = (μ ^ (k + 1)) • x := by rw [ih, map_smul, hx, smul_smul, ← pow_succ]
    calc YK (UK x) = (YK * UK) x := rfl
      _ = (UK * YK ^ t.val) x := by rw [hYUK]
      _ = UK ((YK ^ t.val) x) := rfl
      _ = UK ((μ ^ t.val) • x) := by rw [hpow]
      _ = (μ ^ t.val) • (UK x) := map_smul UK _ x
  have hv_eig_eq : ∀ j : ℕ, YK ((UK ^ j) w) = (ζ ^ (t ^ j).val) • ((UK ^ j) w) := by
    intro j
    induction j with
    | zero => simp [ZMod.val_one, hw_eig]
    | succ j ih =>
      have hdef : (UK ^ (j + 1)) w = UK ((UK ^ j) w) := by rw [pow_succ']; rfl
      rw [hdef]
      have hnext := hstep_eig ih
      rw [← pow_mul, ← hζ_mod ((t ^ j).val * t.val), ← ZMod.val_mul, ← pow_succ] at hnext
      exact hnext
  have hv_ne0 : ∀ j : Fin r, (UK ^ j.1) w ≠ 0 := by
    intro j hj0
    have hsub : r - j.1 + j.1 = r := Nat.sub_add_cancel j.2.le
    have hw_zero : w = 0 := by
      calc w = (1 : Module.End K (Fin d → K)) w := rfl
        _ = (UK ^ r) w := by rw [hUKr]
        _ = (UK ^ (r - j.1 + j.1)) w := by rw [hsub]
        _ = (UK ^ (r - j.1)) ((UK ^ j.1) w) := by rw [pow_add]; rfl
        _ = 0 := by rw [hj0, map_zero]
    exact hw0 hw_zero
  let μ : Fin r → K := fun j ↦ ζ ^ (t ^ j.1).val
  let v : Fin r → (Fin d → K) := fun j ↦ (UK ^ j.1) w
  have hμ_inj : Function.Injective μ := by
    intro j₁ j₂ h12
    have hu_eq : uζ ^ (t ^ j₁.1).val = uζ ^ (t ^ j₂.1).val :=
      Units.ext (by simpa [μ, uζ] using h12)
    rw [pow_inj_mod, hord_uζ, Nat.mod_eq_of_lt (t ^ j₁.1).val_lt,
      Nat.mod_eq_of_lt (t ^ j₂.1).val_lt] at hu_eq
    have ht_eq : t ^ j₁.1 = t ^ j₂.1 := ZMod.val_injective q hu_eq
    have hut_eq : ut ^ j₁.1 = ut ^ j₂.1 := Units.ext (by simpa [ut] using ht_eq)
    rw [pow_inj_mod, hord_ut, Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at hut_eq
    exact Fin.ext hut_eq
  have hv_has : ∀ j : Fin r, YK.HasEigenvector (μ j) (v j) := fun j ↦
    ⟨Module.End.mem_eigenspace_iff.mpr (hv_eig_eq j.1), hv_ne0 j⟩
  have hlin : LinearIndependent K v :=
    Module.End.eigenvectors_linearIndependent' YK μ hμ_inj v hv_has
  have hsum_v : ∑ j : Fin r, (1 : K) • v j = 0 := by
    simp only [one_smul, v]
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ (UK ^ j) w) r, ← LinearMap.sum_apply, hsumUK]
    rfl
  have h10 := Fintype.linearIndependent_iff.mp hlin (fun _ ↦ (1 : K)) hsum_v ⟨0, hr.pos⟩
  exact one_ne_zero h10

private def mulAutToZModEnd {W : Type*} [CommGroup W] {p : ℕ} [Fact p.Prime]
    [Module (ZMod p) (Additive W)] (f : MulAut W) :
    Module.End (ZMod p) (Additive W) where
  toFun x := Additive.ofMul (f (Additive.toMul x))
  map_add' x y := by simp [← ofMul_mul]
  map_smul' c x := by
    let g : Additive W →+ Additive W :=
      { toFun := fun z ↦ Additive.ofMul (f (Additive.toMul z))
        map_zero' := by simp
        map_add' := fun a b ↦ by simp [← ofMul_mul] }
    change g (c • x) = c • g x
    rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul, map_nsmul, Nat.cast_smul_eq_nsmul]

private lemma mulAutToZModEnd_one {W : Type*} [CommGroup W] {p : ℕ} [Fact p.Prime]
    [Module (ZMod p) (Additive W)] :
    mulAutToZModEnd (p := p) (1 : MulAut W) = 1 := by
  ext x
  rfl

private lemma mulAutToZModEnd_mul {W : Type*} [CommGroup W] {p : ℕ} [Fact p.Prime]
    [Module (ZMod p) (Additive W)] (f₁ f₂ : MulAut W) :
    mulAutToZModEnd (p := p) (f₁ * f₂) =
      mulAutToZModEnd (p := p) f₁ * mulAutToZModEnd (p := p) f₂ := by
  ext x
  rfl

private lemma mulAutToZModEnd_pow {W : Type*} [CommGroup W] {p : ℕ} [Fact p.Prime]
    [Module (ZMod p) (Additive W)] (f : MulAut W) (k : ℕ) :
    mulAutToZModEnd (p := p) (f ^ k) = (mulAutToZModEnd (p := p) f) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, mulAutToZModEnd_one]
  | succ k ih => rw [pow_succ, pow_succ, mulAutToZModEnd_mul, ih]

/-- Commutative group structure on the center of a subgroup. -/
@[instance_reducible]
local instance instCenterCommGroup {G : Type*} [Group G] (F : Subgroup G) :
    CommGroup (Subgroup.center F) :=
  { (inferInstance : Group (Subgroup.center F)) with
    mul_comm := fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp b.2 a) }

private lemma withZModModule {M : Type*} [AddCommGroup M] {p : ℕ}
    (hnsmul : ∀ x : M, p • x = 0) {P : Prop}
    (h : ∀ [Module (ZMod p) M], P) : P :=
  @h (AddCommGroup.zmodModule hnsmul)

private lemma pow_mul_conjCenter_prod {G : Type*} [Group G] (F : Subgroup G) [F.Normal]
    (v : Subgroup.center F) (a : G) (m : ℕ) :
    ((v.1 : G) * a) ^ m =
      (((∏ j ∈ Finset.range m, conjCenterAut F (a ^ j) v).1 : G)) * a ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, Finset.prod_range_succ, pow_succ]
    have hcoe : (((∏ j ∈ Finset.range m, conjCenterAut F (a ^ j) v) *
        conjCenterAut F (a ^ m) v).1 : G) =
        ((∏ j ∈ Finset.range m, conjCenterAut F (a ^ j) v).1 : G) *
          (a ^ m * (v.1 : G) * (a ^ m)⁻¹) := rfl
    rw [hcoe]
    group

/-- **Classification of solvable non-nilpotent $\mathrm{CP}_1$-groups** (Deaconescu;
Cheng–Deaconescu–Lang–Shi): a finite $\mathrm{CP}_1$-group $G$ is solvable and non-nilpotent if and
only if there exist distinct primes $p \neq q$, a Sylow $p$-subgroup $P$ of $G$, and a Sylow
$q$-subgroup $Q$ of $G$ such that $Q$ is a Frobenius complement in $G$, the Frobenius kernel of $Q$
equals $P$, $P$ has exponent $p$, and $|Q| = q$. -/
theorem IsCP1.isSolvable_and_not_isNilpotent_iff {G : Type*} [Group G] [Finite G] (hG : IsCP1 G) :
    IsSolvable G ∧ ¬ IsNilpotent G ↔
      ∃ (p q : ℕ) (_ : Fact p.Prime) (_ : Fact q.Prime) (P : Sylow p G) (Q : Sylow q G)
        (hQ : TauCeti.IsFrobeniusComplement (Q : Subgroup G)),
        p ≠ q ∧
        TauCeti.frobeniusKernelSubgroup hQ.isTISubgroup = (P : Subgroup G) ∧
        Monoid.exponent P = p ∧
        Nat.card Q = q := by
  constructor
  · rintro ⟨hsolv, hnot_nilp⟩
    have hntG : Nontrivial G := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact hnot_nilp inferInstance
    have hF_norm_inst : (Subgroup.fittingSubgroup G).Normal := inferInstance
    have hF_nilp_inst : IsNilpotent ↥(Subgroup.fittingSubgroup G) := inferInstance
    let F : Subgroup G := Subgroup.fittingSubgroup G
    have hF_norm : F.Normal := hF_norm_inst
    have hF_nilp : IsNilpotent F := hF_nilp_inst
    have hF_ne_bot : F ≠ ⊥ := Subgroup.fittingSubgroup_ne_bot_of_isSolvable (G := G)
    have hntF : Nontrivial F := F.bot_or_nontrivial.resolve_left hF_ne_bot
    obtain ⟨p, hp, hFp, hexpF⟩ :=
      ((hG.subgroup F).isNilpotent_iff_exponent_eq_prime).mp hF_nilp
    have : Fact p.Prime := ⟨hp⟩
    have hexpF_mem : ∀ x ∈ F, x ^ p = 1 := fun x hx ↦
      congrArg Subtype.val (hexpF ▸ Monoid.pow_exponent_eq_one (⟨x, hx⟩ : F))
    have hF_ne_top : F ≠ ⊤ := fun htop ↦
      hnot_nilp ((Subgroup.fittingSubgroup_eq_top_iff (G := G)).mp htop)
    let π : G →* G ⧸ F := QuotientGroup.mk' F
    have hπ_surj : Function.Surjective π := QuotientGroup.mk'_surjective F
    have hnt_Gbar : Nontrivial (G ⧸ F) := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      refine hF_ne_top (eq_top_iff.mpr fun x _ ↦ ?_)
      have h1 : π x = 1 := Subsingleton.elim (π x) 1
      exact (QuotientGroup.eq_one_iff x).mp h1
    have hGbar_cp1 : IsCP1 (G ⧸ F) := hG.quotient F
    have hfinGbar : Finite (G ⧸ F) := hGbar_cp1.finite
    have hEbar_nilp_inst : IsNilpotent ↥(Subgroup.fittingSubgroup (G ⧸ F)) := inferInstance
    let Ebar : Subgroup (G ⧸ F) := Subgroup.fittingSubgroup (G ⧸ F)
    have hEbar_nilp : IsNilpotent Ebar := hEbar_nilp_inst
    have hEbar_ne_bot : Ebar ≠ ⊥ := Subgroup.fittingSubgroup_ne_bot_of_isSolvable (G := G ⧸ F)
    have hnt_Ebar : Nontrivial Ebar := Ebar.bot_or_nontrivial.resolve_left hEbar_ne_bot
    obtain ⟨q, hq, hEbar_q, hexpEbar⟩ :=
      ((hGbar_cp1.subgroup Ebar).isNilpotent_iff_exponent_eq_prime).mp hEbar_nilp
    have : Fact q.Prime := ⟨hq⟩
    let E : Subgroup G := Ebar.comap π
    have hE_norm : E.Normal := Ebar.normal_comap π
    have hFE : F ≤ E := fun x hx ↦ by
      change π x ∈ Ebar
      have hπ1 : π x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      rw [hπ1]
      exact Ebar.one_mem
    have hpq : p ≠ q := by
      intro heq
      subst heq
      have hEp : IsPGroup p E := by
        intro x
        have hπx : (⟨π x.1, x.2⟩ : Ebar) ^ p = 1 := hexpEbar ▸ Monoid.pow_exponent_eq_one _
        have hxF : x.1 ^ p ∈ F := by
          apply (QuotientGroup.eq_one_iff (x.1 ^ p)).mp
          change π (x.1 ^ p) = 1
          rw [map_pow]
          exact congrArg Subtype.val hπx
        refine ⟨2, Subtype.ext ?_⟩
        change x.1 ^ (p ^ 2) = 1
        rw [sq, pow_mul]
        exact hexpF_mem (x.1 ^ p) hxF
      have hE_nilp : IsNilpotent E := hEp.isNilpotent
      have hEF : E ≤ F :=
        (Subgroup.le_fittingSubgroup_iff_of_normal (G := G) (N := E)).mpr hE_nilp
      obtain ⟨zbar, hzbar⟩ := exists_ne (1 : Ebar)
      obtain ⟨g, hg⟩ := hπ_surj zbar.1
      have hgE : g ∈ E := by change π g ∈ Ebar; rw [hg]; exact zbar.2
      have hgF : g ∈ F := hEF hgE
      have hπg1 : π g = 1 := (QuotientGroup.eq_one_iff g).mpr hgF
      rw [hg] at hπg1
      exact hzbar (Subtype.ext hπg1)
    let fE : E →* Ebar :=
      { toFun := fun x ↦ ⟨π x.1, x.2⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun x y ↦ Subtype.ext (map_mul π x.1 y.1) }
    have hfE_surj : Function.Surjective fE := by
      intro z
      obtain ⟨g, hg⟩ := hπ_surj z.1
      exact ⟨⟨g, by change π g ∈ Ebar; rw [hg]; exact z.2⟩, Subtype.ext hg⟩
    have hfE_ker : fE.ker = F.subgroupOf E := by
      ext x
      simp only [MonoidHom.mem_ker, fE, MonoidHom.coe_mk, OneHom.coe_mk, Subtype.ext_iff,
        OneMemClass.coe_one, Subgroup.mem_subgroupOf]
      exact QuotientGroup.eq_one_iff x.1
    have hcardE : Nat.card E = Nat.card Ebar * Nat.card F := by
      have h1 : Nat.card E = Nat.card (E ⧸ fE.ker) * Nat.card fE.ker :=
        Subgroup.card_eq_card_quotient_mul_card_subgroup fE.ker
      have h2 : Nat.card (E ⧸ fE.ker) = Nat.card Ebar :=
        Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective fE hfE_surj).toEquiv
      have h3 : Nat.card fE.ker = Nat.card F := by
        rw [hfE_ker]
        exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hFE).toEquiv
      rw [h1, h2, h3]
    obtain ⟨m, hm_Ebar⟩ := IsPGroup.iff_card.mp hEbar_q
    obtain ⟨n, hn_F⟩ := IsPGroup.iff_card.mp hFp
    let QE : Sylow q E := Classical.arbitrary (Sylow q E)
    let Q₀ : Subgroup G := (QE : Subgroup E).map E.subtype
    have hQ₀_le_E : Q₀ ≤ E := Subgroup.map_subtype_le (QE : Subgroup E)
    have hcard_Q₀ : Nat.card Q₀ = Nat.card Ebar := by
      have hinj : Function.Injective E.subtype := Subtype.val_injective
      have h1 : Nat.card Q₀ = Nat.card QE :=
        Nat.card_congr ((QE : Subgroup E).equivMapOfInjective E.subtype hinj).symm.toEquiv
      rw [h1, Sylow.card_eq_multiplicity, hcardE, hm_Ebar, hn_F]
      have hcop_qn : Nat.Coprime (q ^ m) (p ^ n) :=
        ((Nat.coprime_primes hq hp).mpr hpq.symm).pow m n
      rw [Nat.factorization_mul_apply_of_coprime hcop_qn, Nat.factorization_pow,
        Nat.factorization_pow, Finsupp.coe_smul, Finsupp.coe_smul, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, smul_eq_mul, hq.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd (hp.dvd_iff_eq hq.ne_one |>.not.mpr hpq),
        mul_one, mul_zero, add_zero]
    have hQ₀_q : IsPGroup q Q₀ := IsPGroup.of_card (hcard_Q₀.trans hm_Ebar)
    have hnt_Q₀ : Nontrivial Q₀ := by
      rw [← Finite.one_lt_card_iff_nontrivial, hcard_Q₀]
      exact Finite.one_lt_card
    have hexpQ₀_q : ∀ y : Q₀, y ^ q = 1 := by
      intro y
      by_cases hy : y = 1
      · rw [hy, one_pow]
      · obtain ⟨k, hk⟩ := hQ₀_q y
        have hy_pr : (orderOf y).Prime := (hG.subgroup Q₀).prime_orderOf hy
        have hdvd : orderOf y ∣ q ^ k := orderOf_dvd_of_pow_eq_one hk
        have heq_ord : orderOf y = q :=
          Nat.prime_eq_prime_of_dvd_pow hy_pr hq hdvd
        rw [← heq_ord, pow_orderOf_eq_one]
    have hfpf_F : ∀ {y : G}, orderOf y = q → ∀ {x : G}, x ∈ F → y * x * y⁻¹ = x → x = 1 := by
      intro y hy x hxF hconj
      by_contra hx1
      have hcomm : Commute x y := by
        change x * y = y * x
        calc x * y = (y * x * y⁻¹) * y := by rw [hconj]
          _ = y * x := by group
      exact hG.not_commute_of_prime_orderOf_ne hp hq hpq
        (orderOf_eq_prime (hexpF_mem x hxF) hx1) hy hcomm
    have hnt_WF : Nontrivial (Subgroup.center F) := hFp.center_nontrivial
    have hexp_WF : ∀ v : Subgroup.center F, v ^ p = 1 := fun v ↦
      Subtype.ext (Subtype.ext (hexpF_mem v.1.1 v.1.2))
    have hcard_Q₀_eq_q : Nat.card Q₀ = q := by
      refine card_eq_prime_of_fixedPointFree_comm hp hq hpq hexp_WF hQ₀_q hexpQ₀_q
        ((conjCenterAut F).comp Q₀.subtype) ?_
      intro y hy v hfix
      have hy_ord : orderOf (y : G) = q := by
        rw [Subgroup.orderOf_coe]
        exact orderOf_eq_prime (hexpQ₀_q y) hy
      have hconjG : (y : G) * (v.1 : G) * (y : G)⁻¹ = (v.1 : G) :=
        congrArg (fun w : Subgroup.center F ↦ (w.1 : G)) hfix
      exact Subtype.ext (Subtype.ext (hfpf_F hy_ord v.1.2 hconjG))
    have hdisj_FQ₀ : Disjoint F Q₀ := by
      rw [Subgroup.disjoint_def]
      intro x hxF hxQ₀
      by_contra hx1
      have h1 : orderOf x = p := orderOf_eq_prime (hexpF_mem x hxF) hx1
      have h2 : orderOf x = q := by
        have hxQ_ne : (⟨x, hxQ₀⟩ : Q₀) ≠ 1 := fun h ↦ hx1 (congrArg Subtype.val h)
        change orderOf ((⟨x, hxQ₀⟩ : Q₀) : G) = q
        rw [Subgroup.orderOf_coe]
        exact orderOf_eq_prime (hexpQ₀_q ⟨x, hxQ₀⟩) hxQ_ne
      exact hpq (h1.symm.trans h2)
    have hFQ₀_eq_E : F ⊔ Q₀ = E := by
      have hle : F ⊔ Q₀ ≤ E := sup_le hFE hQ₀_le_E
      have hcomp_sub : (F.subgroupOf (F ⊔ Q₀)).IsComplement' (Q₀.subgroupOf (F ⊔ Q₀)) := by
        refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ ?_ ?_
        · rw [Subgroup.disjoint_def]
          intro x hxF hxQ
          exact Subtype.ext (Subgroup.disjoint_def.mp hdisj_FQ₀ hxF hxQ)
        · ext x
          simp only [Set.mem_univ, iff_true]
          have hx_mem : x.1 ∈ (F : Set G) * (Q₀ : Set G) := by
            rw [← coe_sup_eq_mul_of_left_normal F Q₀]
            exact x.2
          obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp hx_mem
          exact Set.mem_mul.mpr ⟨⟨a, (le_sup_left : F ≤ F ⊔ Q₀) ha⟩, ha,
            ⟨b, (le_sup_right : Q₀ ≤ F ⊔ Q₀) hb⟩, hb, Subtype.ext hab⟩
      have hcard_sup : Nat.card ↥(F ⊔ Q₀) = Nat.card E := by
        have hmul := Nat.card_prod (F.subgroupOf (F ⊔ Q₀)) (Q₀.subgroupOf (F ⊔ Q₀)) ▸
          Nat.card_congr (Equiv.ofBijective _ hcomp_sub)
        have hcF : Nat.card ↥(F.subgroupOf (F ⊔ Q₀)) = Nat.card F :=
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_left).toEquiv
        have hcQ : Nat.card ↥(Q₀.subgroupOf (F ⊔ Q₀)) = Nat.card Q₀ :=
          Nat.card_congr (Subgroup.subgroupOfEquivOfLe le_sup_right).toEquiv
        rw [hcF, hcQ, hcard_Q₀, mul_comm, ← hcardE] at hmul
        exact hmul.symm
      exact Subgroup.eq_of_le_of_card_ge hle hcard_sup.ge
    let NQ : Subgroup G := Subgroup.normalizer (Q₀ : Set G)
    have hQ₀_le_NQ : Q₀ ≤ NQ := Subgroup.le_normalizer
    have hsup_top : F ⊔ NQ = ⊤ := by
      have hfrat : NQ ⊔ E = ⊤ := Sylow.normalizer_sup_eq_top QE
      calc F ⊔ NQ = F ⊔ Q₀ ⊔ NQ := by rw [sup_assoc, sup_of_le_right hQ₀_le_NQ]
        _ = E ⊔ NQ := by rw [hFQ₀_eq_E]
        _ = NQ ⊔ E := sup_comm E NQ
        _ = ⊤ := hfrat
    have hdisj_FNQ : Disjoint F NQ := by
      rw [Subgroup.disjoint_def]
      intro x hxF hxNQ
      obtain ⟨y, hy1⟩ := exists_ne (1 : Q₀)
      have hy_ord : orderOf (y : G) = q := by
        rw [Subgroup.orderOf_coe]
        exact orderOf_eq_prime (hexpQ₀_q y) hy1
      let c : G := x * y.1 * x⁻¹ * y.1⁻¹
      have hcF : c ∈ F := by
        have h1 : y.1 * x⁻¹ * y.1⁻¹ ∈ F := hF_norm.conj_mem x⁻¹ (F.inv_mem hxF) y.1
        simpa [c, mul_assoc] using F.mul_mem hxF h1
      have hcQ₀ : c ∈ Q₀ := by
        have h1 : x * y.1 * x⁻¹ ∈ Q₀ := (Subgroup.mem_normalizer_iff.mp hxNQ y.1).mp y.2
        exact Q₀.mul_mem h1 (Q₀.inv_mem y.2)
      have hc1 : c = 1 := Subgroup.disjoint_def.mp hdisj_FQ₀ hcF hcQ₀
      have hconj : y.1 * x * y.1⁻¹ = x := by
        have hxy : x * y.1 * x⁻¹ = y.1 := mul_inv_eq_one.mp hc1
        calc y.1 * x * y.1⁻¹ = (x * y.1 * x⁻¹) * x * y.1⁻¹ := by rw [hxy]
          _ = x * (y.1 * y.1⁻¹) := by group
          _ = x := by group
      exact hfpf_F hy_ord hxF hconj
    have hπ_inj_NQ : Function.Injective (π.comp NQ.subtype) := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro x hx
      have hxF : x.1 ∈ F := (QuotientGroup.eq_one_iff x.1).mp hx
      exact Subtype.ext (Subgroup.disjoint_def.mp hdisj_FNQ hxF x.2)
    have hmap_Q₀_eq_Ebar : Q₀.map π = Ebar := by
      have hle : Q₀.map π ≤ Ebar := by
        rintro _ ⟨x, hx, rfl⟩
        exact hQ₀_le_E hx
      have hcard_map : Nat.card ↥(Q₀.map π) = Nat.card Ebar := by
        let φQ : Q₀ → ↥(Q₀.map π) := fun a ↦ ⟨π a.1, a.1, a.2, rfl⟩
        have hbij : Function.Bijective φQ := by
          refine ⟨fun a b hab ↦ ?_, fun ⟨_, x, hx, hπx⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hπx⟩⟩
          have h1 : (π.comp NQ.subtype) ⟨a.1, hQ₀_le_NQ a.2⟩ =
              (π.comp NQ.subtype) ⟨b.1, hQ₀_le_NQ b.2⟩ := congrArg Subtype.val hab
          have h2 : (⟨a.1, hQ₀_le_NQ a.2⟩ : NQ) = ⟨b.1, hQ₀_le_NQ b.2⟩ := hπ_inj_NQ h1
          have h3 : (a : G) = (b : G) := congrArg (Subtype.val : NQ → G) h2
          exact Subtype.ext h3
        rw [← Nat.card_congr (Equiv.ofBijective φQ hbij), hcard_Q₀]
      exact Subgroup.eq_of_le_of_card_ge hle hcard_map.ge
    have hNQ_le_Q₀ : NQ ≤ Q₀ := by
      by_contra hnot_le
      obtain ⟨u₀, hu₀NQ, hu₀_not_Q₀⟩ : ∃ u₀ ∈ NQ, u₀ ∉ Q₀ := by
        by_contra hall
        push Not at hall
        exact hnot_le hall
      have hu₀_ne1 : u₀ ≠ 1 := fun h1 ↦ hu₀_not_Q₀ (h1 ▸ Q₀.one_mem)
      let r : ℕ := orderOf u₀
      have hr : r.Prime := hG.prime_orderOf hu₀_ne1
      have hnot_cent : ¬ ∀ y ∈ Q₀, u₀ * y = y * u₀ := by
        intro hcent
        have hπu_cent : π u₀ ∈ Subgroup.centralizer (Ebar : Set (G ⧸ F)) := by
          rw [Subgroup.mem_centralizer_iff, ← hmap_Q₀_eq_Ebar]
          rintro _ ⟨y, hy, rfl⟩
          simp only [← map_mul, hcent y hy]
        have hπu_Ebar : π u₀ ∈ Ebar :=
          Subgroup.centralizer_fittingSubgroup_le_of_isSolvable (G := G ⧸ F) hπu_cent
        rw [← hmap_Q₀_eq_Ebar] at hπu_Ebar
        obtain ⟨y, hyQ, hyπ⟩ := hπu_Ebar
        have heq_NQ : (⟨y, hQ₀_le_NQ hyQ⟩ : NQ) = ⟨u₀, hu₀NQ⟩ := hπ_inj_NQ hyπ
        have hyu : y = u₀ := congrArg Subtype.val heq_NQ
        exact hu₀_not_Q₀ (hyu ▸ hyQ)
      push Not at hnot_cent
      obtain ⟨y₀, hy₀Q, hy₀_nc⟩ := hnot_cent
      have hy₀_ne1 : y₀ ≠ 1 := fun h1 ↦ hy₀_nc (by simp [h1])
      have hy₀_ord : orderOf y₀ = q := by
        change orderOf ((⟨y₀, hy₀Q⟩ : Q₀) : G) = q
        rw [Subgroup.orderOf_coe]
        exact orderOf_eq_prime (hexpQ₀_q ⟨y₀, hy₀Q⟩) fun h1 ↦ hy₀_ne1 (congrArg Subtype.val h1)
      have hzp_y₀ : Subgroup.zpowers y₀ = Q₀ := by
        refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hy₀Q) ?_
        rw [Nat.card_zpowers, hy₀_ord, hcard_Q₀_eq_q]
      have hconj_mem : u₀ * y₀ * u₀⁻¹ ∈ Subgroup.zpowers y₀ := by
        rw [hzp_y₀]
        exact (Subgroup.mem_normalizer_iff.mp hu₀NQ y₀).mp hy₀Q
      obtain ⟨k_int, hk_int⟩ := Subgroup.mem_zpowers_iff.mp hconj_mem
      let t : ZMod q := (k_int : ZMod q)
      have hy₀_q : y₀ ^ q = 1 := hy₀_ord ▸ pow_orderOf_eq_one y₀
      have hy₀_mod : ∀ m : ℕ, y₀ ^ (m % q) = y₀ ^ m := fun m ↦ by
        conv_rhs => rw [← Nat.div_add_mod m q, pow_add, pow_mul, hy₀_q, one_pow, one_mul]
      have hconj_t : u₀ * y₀ * u₀⁻¹ = y₀ ^ t.val := by
        rw [← hk_int]
        have hmod_nonneg : 0 ≤ k_int % (q : ℤ) :=
          Int.emod_nonneg k_int (Nat.cast_ne_zero.mpr hq.ne_zero)
        have hzpow : y₀ ^ k_int = y₀ ^ (k_int % (q : ℤ)).toNat := by
          conv_lhs =>
            rw [← Int.mul_ediv_add_emod k_int q, zpow_add, zpow_mul, zpow_natCast, hy₀_q,
              one_zpow, one_mul, ← Int.toNat_of_nonneg hmod_nonneg, zpow_natCast]
        have hval_eq : t.val = (k_int % (q : ℤ)).toNat := by
          have hmod_lt : k_int % (q : ℤ) < q :=
            Int.emod_lt_of_pos k_int (Nat.cast_pos.mpr hq.pos)
          have hcast : ((k_int % (q : ℤ)).toNat : ZMod q) = t := by
            have h1 : ((k_int % (q : ℤ)).toNat : ℤ) = k_int % (q : ℤ) :=
              Int.toNat_of_nonneg hmod_nonneg
            have h2 := congrArg (Int.cast : ℤ → ZMod q) h1
            rw [Int.cast_natCast, ZMod.intCast_mod] at h2
            exact h2
          rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt]
          omega
        rw [hzpow, hval_eq]
      have ht0 : t ≠ 0 := by
        intro h0
        rw [h0, ZMod.val_zero, pow_zero] at hconj_t
        have : y₀ = 1 := by
          calc y₀ = u₀⁻¹ * (u₀ * y₀ * u₀⁻¹) * u₀ := by group
            _ = 1 := by rw [hconj_t]; group
        exact hy₀_ne1 this
      have ht1 : t ≠ 1 := by
        intro h1
        have : Fact (1 < q) := ⟨hq.one_lt⟩
        rw [h1, ZMod.val_one, pow_one] at hconj_t
        exact hy₀_nc (eq_mul_of_mul_inv_eq hconj_t)
      have hconj_pow : ∀ j : ℕ, u₀ ^ j * y₀ * (u₀ ^ j)⁻¹ = y₀ ^ (t ^ j).val := by
        intro j
        induction j with
        | zero =>
          have : Fact (1 < q) := ⟨hq.one_lt⟩
          simp [ZMod.val_one]
        | succ j ih =>
          have hstep : u₀ ^ (j + 1) * y₀ * (u₀ ^ (j + 1))⁻¹ =
              u₀ * (u₀ ^ j * y₀ * (u₀ ^ j)⁻¹) * u₀⁻¹ := by
            rw [pow_succ']
            group
          rw [hstep, ih]
          have hpow_conj : ∀ m : ℕ, u₀ * y₀ ^ m * u₀⁻¹ = (u₀ * y₀ * u₀⁻¹) ^ m := fun m ↦ by
            simp
          rw [hpow_conj, hconj_t, ← pow_mul, ← hy₀_mod (t.val * (t ^ j).val), ← ZMod.val_mul,
            ← pow_succ']
      have htr : t ^ r = 1 := by
        have hr_eq := hconj_pow r
        have hu₀r : u₀ ^ r = 1 := pow_orderOf_eq_one u₀
        rw [hu₀r, one_mul, inv_one, mul_one] at hr_eq
        have : Fact (1 < q) := ⟨hq.one_lt⟩
        have h1 : y₀ ^ (1 : ZMod q).val = y₀ ^ (t ^ r).val := by
          simpa [ZMod.val_one] using hr_eq
        rw [pow_inj_mod, hy₀_ord, Nat.mod_eq_of_lt (1 : ZMod q).val_lt,
          Nat.mod_eq_of_lt (t ^ r).val_lt] at h1
        exact (ZMod.val_injective q h1).symm
      let W := Subgroup.center F
      have hnsmul : ∀ x : Additive W, p • x = 0 := fun x ↦ by
        change Additive.ofMul (Additive.toMul x ^ p) = 0
        rw [hexp_WF (Additive.toMul x), ofMul_one]
      refine withZModModule hnsmul ?_
      intro instModW
      let Y : Module.End (ZMod p) (Additive W) :=
        mulAutToZModEnd (p := p) (conjCenterAut F y₀)
      let U : Module.End (ZMod p) (Additive W) :=
        mulAutToZModEnd (p := p) (conjCenterAut F u₀⁻¹)
      have hYU : Y * U = U * Y ^ t.val := by
        rw [← mulAutToZModEnd_mul, ← mulAutToZModEnd_pow, ← mulAutToZModEnd_mul,
          ← map_mul (conjCenterAut F), ← map_pow (conjCenterAut F),
          ← map_mul (conjCenterAut F)]
        have hrel : y₀ * u₀⁻¹ = u₀⁻¹ * y₀ ^ t.val := by
          calc y₀ * u₀⁻¹ = u₀⁻¹ * (u₀ * y₀ * u₀⁻¹) := by group
            _ = u₀⁻¹ * y₀ ^ t.val := by rw [hconj_t]
        rw [hrel]
      have hUr : U ^ r = 1 := by
        rw [← mulAutToZModEnd_pow, ← map_pow (conjCenterAut F), inv_pow,
          pow_orderOf_eq_one u₀, inv_one, map_one, mulAutToZModEnd_one]
      have hsumY : ∑ i ∈ Finset.range q, Y ^ i = 0 := by
        ext x
        rw [LinearMap.sum_apply, LinearMap.zero_apply]
        let w_prod : W := ∏ i ∈ Finset.range q, (conjCenterAut F (y₀ ^ i)) (Additive.toMul x)
        have hfix : conjCenterAut F y₀ w_prod = w_prod := by
          simp only [w_prod, map_prod, ← MulAut.mul_apply, ← map_mul (conjCenterAut F),
            ← pow_succ']
          let f : ℕ → W := fun i ↦ (conjCenterAut F (y₀ ^ i)) (Additive.toMul x)
          have h1 : ∏ i ∈ Finset.range (q + 1), f i =
              (∏ i ∈ Finset.range q, f (i + 1)) * f 0 := Finset.prod_range_succ' f q
          have h2 : ∏ i ∈ Finset.range (q + 1), f i =
              (∏ i ∈ Finset.range q, f i) * f q := Finset.prod_range_succ f q
          have hfq : f q = f 0 := by dsimp [f]; rw [hy₀_q, pow_zero]
          rw [h2, hfq] at h1
          exact mul_right_cancel h1.symm
        have hw1 : w_prod = 1 := by
          have hconjG : y₀ * (w_prod.1 : G) * y₀⁻¹ = (w_prod.1 : G) :=
            congrArg (fun z : W ↦ (z.1 : G)) hfix
          exact Subtype.ext (Subtype.ext (hfpf_F hy₀_ord w_prod.1.2 hconjG))
        have hadd : (∑ i ∈ Finset.range q, (Y ^ i) x) = Additive.ofMul w_prod := by
          simp only [Y, ← mulAutToZModEnd_pow, ← map_pow (conjCenterAut F)]
          rw [ofMul_prod]
          rfl
        rw [hadd, hw1, ofMul_one]
      have hsumU : ∑ j ∈ Finset.range r, U ^ j = 0 := by
        ext x
        rw [LinearMap.sum_apply, LinearMap.zero_apply]
        let vW : W := Additive.toMul x
        let w_prod : W := ∏ j ∈ Finset.range r, (conjCenterAut F (u₀⁻¹ ^ j)) vW
        have hwG : (w_prod.1 : G) = ((vW.1 : G) * u₀⁻¹) ^ r := by
          rw [pow_mul_conjCenter_prod F vW u₀⁻¹ r, inv_pow, pow_orderOf_eq_one u₀, inv_one,
            mul_one]
        have hw1 : w_prod = 1 := by
          by_contra hw_ne1
          have hwG_ne1 : (w_prod.1 : G) ≠ 1 := fun h1 ↦ hw_ne1 (Subtype.ext (Subtype.ext h1))
          let g : G := (vW.1 : G) * u₀⁻¹
          have hgr_ne1 : g ^ r ≠ 1 := hwG ▸ hwG_ne1
          have hg_ne1 : g ≠ 1 := fun h1 ↦ hgr_ne1 (by rw [h1, one_pow])
          have hs_prime : (orderOf g).Prime := hG.prime_orderOf hg_ne1
          have hgrp_eq1 : g ^ (r * p) = 1 := by
            rw [pow_mul, ← hwG]
            exact hexpF_mem w_prod.1.1 w_prod.1.2
          have hdvd_rp : orderOf g ∣ r * p := orderOf_dvd_of_pow_eq_one hgrp_eq1
          rcases hs_prime.dvd_mul.mp hdvd_rp with hdvd_r | hdvd_p
          · have heq_r : orderOf g = r :=
              (Nat.dvd_prime hr).mp hdvd_r |>.resolve_left hs_prime.ne_one
            exact hgr_ne1 (heq_r ▸ pow_orderOf_eq_one g)
          · have heq_p : orderOf g = p :=
              (Nat.dvd_prime hp).mp hdvd_p |>.resolve_left hs_prime.ne_one
            have hgp1 : g ^ p = 1 := heq_p ▸ pow_orderOf_eq_one g
            have hπg : π g = π u₀⁻¹ := by
              simp only [g, map_mul]
              have hπv : π vW.1.1 = 1 := (QuotientGroup.eq_one_iff vW.1.1).mpr vW.1.2
              rw [hπv, one_mul]
            have hπup : π (u₀⁻¹ ^ p) = 1 := by
              rw [map_pow, ← hπg, ← map_pow, hgp1, map_one]
            have hupF : u₀⁻¹ ^ p ∈ F := (QuotientGroup.eq_one_iff (u₀⁻¹ ^ p)).mp hπup
            have hupNQ : u₀⁻¹ ^ p ∈ NQ := NQ.pow_mem (NQ.inv_mem hu₀NQ) p
            have hup1 : u₀⁻¹ ^ p = 1 := Subgroup.disjoint_def.mp hdisj_FNQ hupF hupNQ
            have hu₀p1 : u₀ ^ p = 1 := inv_eq_one.mp (inv_pow u₀ p ▸ hup1)
            have hr_eq_p : r = p :=
              (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hu₀p1) |>.resolve_left hr.ne_one
            exact hgr_ne1 (hr_eq_p ▸ hgp1)
        have hadd : (∑ j ∈ Finset.range r, (U ^ j) x) = Additive.ofMul w_prod := by
          simp only [U, ← mulAutToZModEnd_pow, ← map_pow (conjCenterAut F)]
          rw [ofMul_prod]
          rfl
        rw [hadd, hw1, ofMul_one]
      exact no_semilinear_eigenshift_endomorphisms hq hr hpq Y U t ht0 ht1 htr hYU hUr
        hsumY hsumU
    have hNQ_eq_Q₀ : NQ = Q₀ := le_antisymm hNQ_le_Q₀ hQ₀_le_NQ
    have hFQ₀_top : F ⊔ Q₀ = ⊤ := hNQ_eq_Q₀ ▸ hsup_top
    have hFQ₀_comp : F.IsComplement' Q₀ := by
      refine Subgroup.isComplement'_of_disjoint_and_mul_eq_univ hdisj_FQ₀ ?_
      rw [← coe_sup_eq_mul_of_left_normal F Q₀, hFQ₀_top, Subgroup.coe_top]
    have hcardG_eq : Nat.card G = p ^ n * q := by
      have hmul := Nat.card_prod F Q₀ ▸ Nat.card_congr (Equiv.ofBijective _ hFQ₀_comp)
      rw [← hmul, hn_F, hcard_Q₀_eq_q]
    obtain ⟨P, hFP⟩ := hFp.exists_le_sylow
    have hP_eq : (P : Subgroup G) = F := by
      refine (Subgroup.eq_of_le_of_card_ge hFP ?_).symm
      obtain ⟨a, ha⟩ := IsPGroup.iff_card.mp P.isPGroup
      have hdvd : p ^ a ∣ p ^ n * q :=
        ha ▸ hcardG_eq ▸ Subgroup.card_subgroup_dvd_card (P : Subgroup G)
      have hcop : Nat.Coprime (p ^ a) q := ((Nat.coprime_primes hp hq).mpr hpq).pow_left a
      have hdvd_pn : p ^ a ∣ p ^ n := hcop.dvd_of_dvd_mul_right hdvd
      rw [hn_F, ha]
      exact Nat.le_of_dvd (pow_pos hp.pos n) hdvd_pn
    obtain ⟨Q, hQ₀Q⟩ := hQ₀_q.exists_le_sylow
    have hQ_eq : (Q : Subgroup G) = Q₀ := by
      refine (Subgroup.eq_of_le_of_card_ge hQ₀Q ?_).symm
      obtain ⟨b, hb⟩ := IsPGroup.iff_card.mp Q.isPGroup
      have hdvd : q ^ b ∣ q * p ^ n := by
        rw [mul_comm]
        exact hb ▸ hcardG_eq ▸ Subgroup.card_subgroup_dvd_card (Q : Subgroup G)
      have hcop : Nat.Coprime (q ^ b) (p ^ n) :=
        ((Nat.coprime_primes hq hp).mpr hpq.symm).pow b n
      have hdvd_q : q ^ b ∣ q := hcop.dvd_of_dvd_mul_right hdvd
      rw [hcard_Q₀_eq_q, hb]
      exact Nat.le_of_dvd hq.pos hdvd_q
    have hQ₀_ne_bot : Q₀ ≠ ⊥ := fun hbot ↦ by
      have : Nat.card Q₀ = 1 := hbot ▸ Subgroup.card_bot
      have := hq.two_le
      omega
    have hQ₀_ne_top : Q₀ ≠ ⊤ := fun htop ↦
      hF_ne_bot (eq_bot_iff.mpr fun x hxF ↦
        Subgroup.disjoint_def.mp hdisj_FQ₀ hxF (htop ▸ Subgroup.mem_top x))
    have hfpf_conj : ∀ h : Q₀, h ≠ 1 →
        MonoidHom.FixedPointFree (MulAut.conjNormal (h : G) : MulAut F) := by
      intro h hh1 x hfix
      have hy_ord : orderOf (h : G) = q := by
        rw [Subgroup.orderOf_coe]
        exact orderOf_eq_prime (hexpQ₀_q h) hh1
      have hconjG : (h : G) * (x : G) * (h : G)⁻¹ = (x : G) := congrArg Subtype.val hfix
      exact Subtype.ext (hfpf_F hy_ord x.2 hconjG)
    have hQ₀_frob : TauCeti.IsFrobeniusComplement Q₀ :=
      TauCeti.isFrobeniusComplement_of_isComplement'_of_fixedPointFree
        hFQ₀_comp hQ₀_ne_bot hQ₀_ne_top hfpf_conj
    have hQ_frob : TauCeti.IsFrobeniusComplement (Q : Subgroup G) := hQ_eq.symm ▸ hQ₀_frob
    have hPQ_comp : (P : Subgroup G).IsComplement' (Q : Subgroup G) :=
      hP_eq.symm ▸ hQ_eq.symm ▸ hFQ₀_comp
    refine ⟨p, q, ⟨hp⟩, ⟨hq⟩, P, Q, hQ_frob, hpq, ?_, ?_, ?_⟩
    · exact TauCeti.frobeniusKernelSubgroup_eq_of_isComplement' hQ_frob.isTISubgroup hPQ_comp
    · rw [hP_eq]
      exact hexpF
    · rw [hQ_eq]
      exact hcard_Q₀_eq_q
  · rintro ⟨p, q, hp, hq, P, Q, hQ, _, hker, hexpP, hcardQ⟩
    have hnormP : (P : Subgroup G).Normal :=
      hker ▸ TauCeti.frobeniusKernelSubgroup_normal hQ.isTISubgroup
    have hPQ : (P : Subgroup G).IsComplement' (Q : Subgroup G) :=
      hker ▸ TauCeti.frobeniusKernel_isComplement' hQ.isTISubgroup
    have hexpP_mem : ∀ x ∈ (P : Subgroup G), x ^ p = 1 := fun x hx ↦
      congrArg Subtype.val (hexpP ▸ Monoid.pow_exponent_eq_one (⟨x, hx⟩ : P))
    obtain ⟨_, hsolv, hnot_nilp, _, _, _⟩ :=
      isCP1_of_isFrobeniusComplement_sylow_prime hp.out hq.out hQ hPQ hexpP_mem hcardQ
    exact ⟨hsolv, hnot_nilp⟩

/-- Joint characterization of finite solvable non-nilpotent $\mathrm{CP}_1$-groups as Frobenius
groups $P \rtimes Q$ with prime-exponent Sylow $p$-subgroup kernel $P$ and prime-order Sylow
$q$-subgroup complement $Q$. -/
theorem isCP1_and_isSolvable_and_not_isNilpotent_iff {G : Type*} [Group G] [Finite G] :
    IsCP1 G ∧ IsSolvable G ∧ ¬ IsNilpotent G ↔
      ∃ (p q : ℕ) (_ : Fact p.Prime) (_ : Fact q.Prime) (P : Sylow p G) (Q : Sylow q G)
        (hQ : TauCeti.IsFrobeniusComplement (Q : Subgroup G)),
        p ≠ q ∧
        TauCeti.frobeniusKernelSubgroup hQ.isTISubgroup = (P : Subgroup G) ∧
        Monoid.exponent P = p ∧
        Nat.card Q = q := by
  refine ⟨fun ⟨hG, hs, hn⟩ ↦ hG.isSolvable_and_not_isNilpotent_iff.mp ⟨hs, hn⟩, ?_⟩
  rintro ⟨p, q, hp, hq, P, Q, hQ, _, hker, hexpP, hcardQ⟩
  have hnormP : (P : Subgroup G).Normal :=
    hker ▸ TauCeti.frobeniusKernelSubgroup_normal hQ.isTISubgroup
  have hPQ : (P : Subgroup G).IsComplement' (Q : Subgroup G) :=
    hker ▸ TauCeti.frobeniusKernel_isComplement' hQ.isTISubgroup
  have hexpP_mem : ∀ x ∈ (P : Subgroup G), x ^ p = 1 := fun x hx ↦
    congrArg Subtype.val (hexpP ▸ Monoid.pow_exponent_eq_one (⟨x, hx⟩ : P))
  obtain ⟨hcp1, hsolv, hnot_nilp, _, _, _⟩ :=
    isCP1_of_isFrobeniusComplement_sylow_prime hp.out hq.out hQ hPQ hexpP_mem hcardQ
  exact ⟨hcp1, hsolv, hnot_nilp⟩

end FrobeniusClassification

section Witnesses

/-- Positive witness ($p = 3, q = 2, |P| = 3$): $\mathrm{Sym}(3)$ is a solvable non-nilpotent
$\mathrm{CP}_1$-group. -/
theorem isCP1_and_isSolvable_and_not_isNilpotent_perm_fin_three :
    IsCP1 (Equiv.Perm (Fin 3)) ∧ IsSolvable (Equiv.Perm (Fin 3)) ∧
      ¬ IsNilpotent (Equiv.Perm (Fin 3)) := by
  obtain ⟨hFrob, hPQ, _, hcardQ, _, _⟩ := isFrobeniusComplement_stabilizer_perm_fin_three
  have hexpP : ∀ x ∈ alternatingGroup (Fin 3), x ^ 3 = 1 := by
    intro x hx
    rw [Equiv.Perm.mem_alternatingGroup] at hx
    revert x hx
    decide
  obtain ⟨hcp1, hsolv, hnot_nilp, _, _, _⟩ :=
    isCP1_of_isFrobeniusComplement_sylow_prime Nat.prime_three Nat.prime_two hFrob hPQ hexpP
      hcardQ
  exact ⟨hcp1, hsolv, hnot_nilp⟩

/-- Positive witness ($p = 2, q = 3, |P| = 4$): the alternating group $A_4$ is a
$\mathrm{CP}_1$-group. -/
theorem isCP1_alternatingGroup_fin_four : IsCP1 (alternatingGroup (Fin 4)) := by
  refine ⟨inferInstance, fun x hx ↦ ?_⟩
  have h23 : x ^ 2 = 1 ∨ x ^ 3 = 1 := by
    obtain ⟨g, hg⟩ := x
    clear hx
    have hg' : Equiv.Perm.sign g = 1 := Equiv.Perm.mem_alternatingGroup.mp hg
    simp only [Subtype.ext_iff, Subgroup.coe_pow, Subgroup.coe_one]
    clear hg
    revert g hg'
    decide
  rcases h23 with h2 | h3
  · rw [orderOf_eq_prime h2 hx]; decide
  · rw [orderOf_eq_prime h3 hx]; decide

private lemma kleinFour_perm_iff (g : Equiv.Perm (Fin 4)) (hg : Equiv.Perm.sign g = 1) :
    g ^ 2 = 1 ↔
      g = 1 ∨ g = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
        g = Equiv.swap 0 2 * Equiv.swap 1 3 ∨
        g = Equiv.swap 0 3 * Equiv.swap 1 2 := by
  revert g hg
  decide

private lemma altFour_coset_decomp (g : Equiv.Perm (Fin 4)) (hg : Equiv.Perm.sign g = 1) :
    let c : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
    g ^ 2 = 1 ∨ (g⁻¹ * c) ^ 2 = 1 ∨ (g⁻¹ * c ^ 2) ^ 2 = 1 := by
  revert g hg
  decide

/-- Positive non-cyclic-kernel witness ($p = 2, q = 3, |P| = 4$): the alternating group $A_4$ is
solvable and non-nilpotent. -/
theorem isSolvable_and_not_isNilpotent_alternatingGroup_fin_four :
    IsSolvable (alternatingGroup (Fin 4)) ∧ ¬ IsNilpotent (alternatingGroup (Fin 4)) := by
  let x₃ : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  have hsolv : IsSolvable (alternatingGroup (Fin 4)) := by
    let V : Subgroup (alternatingGroup (Fin 4)) :=
      { carrier := {x | x ^ 2 = 1}
        mul_mem' := by
          rintro ⟨a, haA⟩ ⟨b, hbA⟩ ha2 hb2
          have haA' : Equiv.Perm.sign a = 1 := Equiv.Perm.mem_alternatingGroup.mp haA
          have hbA' : Equiv.Perm.sign b = 1 := Equiv.Perm.mem_alternatingGroup.mp hbA
          have ha_cases := (kleinFour_perm_iff a haA').mp (congrArg Subtype.val ha2)
          have hb_cases := (kleinFour_perm_iff b hbA').mp (congrArg Subtype.val hb2)
          apply Subtype.ext
          change (a * b) ^ 2 = 1
          rcases ha_cases with rfl | rfl | rfl | rfl <;>
            rcases hb_cases with rfl | rfl | rfl | rfl <;>
            decide
        one_mem' := one_pow 2
        inv_mem' := fun {x} hx ↦ by
          change x ^ 2 = 1 at hx
          change x⁻¹ ^ 2 = 1
          rw [inv_pow, hx, inv_one] }
    have hV_norm : V.Normal := ⟨fun x hx g ↦ by
      change x ^ 2 = 1 at hx
      change (g * x * g⁻¹) ^ 2 = 1
      calc (g * x * g⁻¹) ^ 2 = (g * x * g⁻¹) * (g * x * g⁻¹) := sq _
        _ = g * (x * x) * g⁻¹ := by simp [mul_assoc]
        _ = g * x ^ 2 * g⁻¹ := by rw [sq]
        _ = 1 := by rw [hx, mul_one, mul_inv_cancel]⟩
    have hsolvV : IsSolvable V := isSolvable_of_comm (by
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      apply Subtype.ext
      change a * b = b * a
      have hab : (a * b) ^ 2 = 1 := V.mul_mem ha hb
      have ha2 : a ^ 2 = 1 := ha
      have hb2 : b ^ 2 = 1 := hb
      have ha' : a⁻¹ = a := inv_eq_iff_mul_eq_one.mpr (by simpa [sq] using ha2)
      have hb' : b⁻¹ = b := inv_eq_iff_mul_eq_one.mpr (by simpa [sq] using hb2)
      calc a * b = a⁻¹ * 1 * b⁻¹ := by rw [mul_one, ha', hb']
        _ = a⁻¹ * (a * b) ^ 2 * b⁻¹ := by rw [hab]
        _ = a⁻¹ * ((a * b) * (a * b)) * b⁻¹ := by rw [sq]
        _ = b * a := by group)
    have hquot_pow : ∀ u : alternatingGroup (Fin 4) ⧸ V,
        ∃ k : ℕ, u = (QuotientGroup.mk' V x₃) ^ k := by
      intro u
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective V u
      have hx_sign : Equiv.Perm.sign x.1 = 1 := Equiv.Perm.mem_alternatingGroup.mp x.2
      rcases altFour_coset_decomp x.1 hx_sign with h0 | h1 | h2
      · refine ⟨0, ?_⟩
        rw [pow_zero]
        exact (QuotientGroup.eq_one_iff x).mpr (Subtype.ext h0)
      · refine ⟨1, ?_⟩
        rw [pow_one]
        exact QuotientGroup.eq.mpr (Subtype.ext h1)
      · refine ⟨2, ?_⟩
        rw [← map_pow]
        exact QuotientGroup.eq.mpr (Subtype.ext h2)
    have hquot_comm : ∀ u w : alternatingGroup (Fin 4) ⧸ V, u * w = w * u := by
      intro u w
      obtain ⟨j, rfl⟩ := hquot_pow u
      obtain ⟨k, rfl⟩ := hquot_pow w
      rw [← pow_add, add_comm, pow_add]
    have hsolvQ : IsSolvable (alternatingGroup (Fin 4) ⧸ V) := isSolvable_of_comm hquot_comm
    exact isSolvable_of_ker_le_range V.subtype (QuotientGroup.mk' V) fun x hx ↦ by
      rw [QuotientGroup.ker_mk'] at hx
      exact ⟨⟨x, hx⟩, rfl⟩
  refine ⟨hsolv, fun hnil ↦ ?_⟩
  obtain ⟨r, hr, _, hexp⟩ := isCP1_alternatingGroup_fin_four.isNilpotent_iff.mp hnil
  let x₂ : alternatingGroup (Fin 4) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by rw [Equiv.Perm.mem_alternatingGroup]; decide⟩
  have hord₂ : orderOf x₂ = 2 := orderOf_eq_prime (by decide) (by decide)
  have hord₃ : orderOf x₃ = 3 := orderOf_eq_prime (by decide) (by decide)
  have hr₂ : 2 = r :=
    (Nat.dvd_prime hr).mp (hord₂ ▸ orderOf_dvd_of_pow_eq_one (hexp x₂)) |>.resolve_left (by decide)
  have hr₃ : 3 = r :=
    (Nat.dvd_prime hr).mp (hord₃ ▸ orderOf_dvd_of_pow_eq_one (hexp x₃)) |>.resolve_left (by decide)
  omega

end Witnesses

end Group
