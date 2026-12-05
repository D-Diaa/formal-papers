module

public import PaperLib.Combinatorics.SymmetricFunction.BiAlphabet
public import PaperLib.RepresentationTheory.WreathProduct.Hyperoctahedral.Irreducible

import PaperLib.Combinatorics.SymmetricFunction.SkewSchur
import PaperLib.RepresentationTheory.RepresentationRing.Mackey
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.LittlewoodRichardson

/-!
# Wreath Frobenius Characteristic and Induced Log-Concavity for Hyperoctahedral Groups

Defines the wreath-product Frobenius characteristic
$\mathrm{ch}_B : R_{\mathbb{C}}(\mathcal{B}_n) \hookrightarrow \Lambda_{\mathbb{Z}}[X, Y]$
(`PaperLib.Hyperoctahedral.frobeniusCharB`), proves its compatibilities with block induction,
$\mathfrak{S}_n$-restriction/induction, and mixed $\mathfrak{S}_a \times \mathcal{B}_b$-induction,
characterizes honesty and multiplicity-freeness via bi-Schur coefficients, and defines general
induced log-concavity (`PaperLib.RepresentationRing.IsInducedLogConcave`,
`PaperLib.RepresentationRing.IsStronglyInducedLogConcave`) with its bi-Schur characterization on
$\mathcal{B}_n$.

## Main declarations

- `PaperLib.Hyperoctahedral.frobeniusCharB`: injective homomorphism sending $[V_{\lambda,\mu}]$ to
  $s_\lambda[X] s_\mu[Y]$.
- `PaperLib.Hyperoctahedral.frobeniusCharB_blockInd`,
  `PaperLib.Hyperoctahedral.repRingFrobenius_res_inclPerm`,
  `PaperLib.Hyperoctahedral.frobeniusCharB_ind_permSubgroup`,
  `PaperLib.Hyperoctahedral.frobeniusCharB_symBlockInd`.
- `PaperLib.Hyperoctahedral.isHonestRep_iff_isBiSchurPositive`,
  `PaperLib.Hyperoctahedral.isMultiplicityFree_iff_biSchurCoeff`.
- `PaperLib.RepresentationRing.IsInducedLogConcave`,
  `PaperLib.RepresentationRing.IsStronglyInducedLogConcave`,
  `PaperLib.Hyperoctahedral.isInducedLogConcave_iff_isBiSchurPositive`,
  `PaperLib.Hyperoctahedral.isStronglyInducedLogConcave_iff_isBiSchurPositive`.

## References

- Ladnor Geissinger and D. Kinch, *Representations of the hyperoctahedral groups*,
  Journal of Algebra **53** (1978), 1--20, DOI `10.1016/0021-8693(78)90200-4`.
- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, DOI `10.1093/oso/9780198534891.001.0001`, ISBN `9780198534891`.
- G. D. James, *The Representation Theory of the Symmetric Group*, Cambridge University Press,
  1984, DOI `10.1017/cbo9781107340732`, ISBN `9780521302364`.
- William Fulton, *Young Tableaux: With Applications to Representation Theory and Geometry*,
  London Mathematical Society Student Texts **35**, Cambridge University Press, 1997,
  ISBN `978-0-521-56724-4`.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped BigOperators

namespace PaperLib

namespace Hyperoctahedral

open TauCeti TauCeti.SymmetricFunction RepresentationRing

@[instance_reducible] private noncomputable def invCard (G : Type*) [Group G] [Finite G] :
    Invertible (Nat.card G : ℂ) :=
  invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

private lemma repRingRes_refl_symm {G : Type*} [Group G] (x : repRing ℂ G) :
    repRingRes ℂ (MulEquiv.refl G).symm.toMonoidHom x = x := by
  rw [MulEquiv.refl_symm, show (MulEquiv.refl G).toMonoidHom = MonoidHom.id G from rfl,
    repRingRes_id, RingHom.id_apply]

private lemma eq_on_irrepBasis {n : ℕ} {M : Type*} [AddCommGroup M]
    (f g : repRing ℂ (Hyperoctahedral n) →+ M)
    (h : ∀ p, f (irrepBipartitionBasis n p) = g (irrepBipartitionBasis n p))
    (x : repRing ℂ (Hyperoctahedral n)) : f x = g x := by
  conv_lhs => rw [← (irrepBipartitionBasis n).sum_repr x]
  conv_rhs => rw [← (irrepBipartitionBasis n).sum_repr x]
  simp only [map_sum, map_zsmul]; exact Finset.sum_congr rfl fun p _ ↦ congrArg (_ • ·) (h p)

private lemma eq_on_spechtBasis {n : ℕ} {M : Type*} [AddCommGroup M]
    (f g : repRing ℂ (Equiv.Perm (Fin n)) →+ M)
    (h : ∀ mu, f (spechtRepRingBasis n mu) = g (spechtRepRingBasis n mu))
    (u : repRing ℂ (Equiv.Perm (Fin n))) : f u = g u := by
  conv_lhs => rw [← (spechtRepRingBasis n).sum_repr u]
  conv_rhs => rw [← (spechtRepRingBasis n).sum_repr u]
  simp only [map_sum, map_zsmul]; exact Finset.sum_congr rfl fun mu _ ↦ congrArg (_ • ·) (h mu)

/-! ### Wreath Frobenius characteristic $\mathrm{ch}_B$ -/

section DefinitionAndBasics

private lemma linearIndependent_biSchur (n : ℕ) :
    LinearIndependent ℤ (fun p : BipartitionOf n ↦ (biSchur ℤ p.2.1 p.2.2 : BiSym ℤ)) := by
  have heq : (fun p : BipartitionOf n ↦ (biSchur ℤ p.2.1 p.2.2 : BiSym ℤ)) =
      fun p ↦ biSchurBasis ℤ (⟨p.1.1, p.2.1⟩, ⟨n - p.1.1, p.2.2⟩) :=
    funext fun p ↦ (biSchurBasis_apply (⟨p.1.1, p.2.1⟩, ⟨n - p.1.1, p.2.2⟩)).symm
  rw [heq]; refine (biSchurBasis ℤ).linearIndependent.comp _ fun p q hpq ↦ ?_
  have hk : p.1 = q.1 := Fin.ext (congrArg Sigma.fst (congrArg Prod.fst hpq))
  obtain ⟨⟨k, _⟩, lp, rp⟩ := p; obtain ⟨⟨k', _⟩, lq, rq⟩ := q; dsimp only at hk; cases hk
  cases (Sigma.mk.inj_iff.mp (congrArg Prod.fst hpq)).2.eq
  cases (Sigma.mk.inj_iff.mp (congrArg Prod.snd hpq)).2.eq; rfl

/-- **Wreath-product Frobenius characteristic** $\mathrm{ch}_B :
$R_{\mathbb{C}}(\mathcal{B}_n) \to+ \Lambda_{\mathbb{Z}} \otimes_{\mathbb{Z}}
\Lambda_{\mathbb{Z}}$ sending $[V_{\lambda,\mu}]$ to $s_\lambda[X] s_\mu[Y]$. -/
noncomputable def frobeniusCharB (n : ℕ) : repRing ℂ (Hyperoctahedral n) →+ BiSym ℤ :=
  ((irrepBipartitionBasis n).constr ℤ fun p ↦ biSchur ℤ p.2.1 p.2.2).toAddMonoidHom

theorem frobeniusCharB_def (n : ℕ) : frobeniusCharB n =
    ((irrepBipartitionBasis n).constr ℤ fun p ↦ biSchur ℤ p.2.1 p.2.2).toAddMonoidHom := (rfl)

theorem frobeniusCharB_irrepBipartitionBasis (n : ℕ) (p : BipartitionOf n) :
    frobeniusCharB n (irrepBipartitionBasis n p) = biSchur ℤ p.2.1 p.2.2 := by
  rw [frobeniusCharB_def, LinearMap.toAddMonoidHom_coe, Module.Basis.constr_basis]

@[simp] theorem frobeniusCharB_of_irrepBipartition {a b n : ℕ} (h : a + b = n)
    (lam : a.Partition) (mu : b.Partition) :
    frobeniusCharB n (SplitK0.of (irrepBipartition h lam mu)) = biSchur ℤ lam mu := by
  rw [of_irrepBipartition_eq_basis h lam mu, frobeniusCharB_irrepBipartitionBasis]
  have hb : n - a = b := (Nat.eq_sub_of_add_eq' h).symm; subst hb; rfl

theorem frobeniusCharB_injective (n : ℕ) : Function.Injective (frobeniusCharB n) := by
  intro x y hxy; rw [← sub_eq_zero, ← (irrepBipartitionBasis n).repr.map_eq_zero_iff]
  have h0 : ((irrepBipartitionBasis n).constr ℤ fun p ↦ biSchur ℤ p.2.1 p.2.2) (x - y) = 0 :=
    (map_sub (frobeniusCharB n) x y).trans (sub_eq_zero.mpr hxy)
  rw [Module.Basis.constr_apply, ← Finsupp.linearCombination_apply] at h0
  exact linearIndependent_iff.mp (linearIndependent_biSchur n) _ h0

private theorem stableSchur_ones_zero (R : Type*) [CommRing R] :
    stableSchur R (Nat.Partition.ones 0) = stableSymmetricOne R :=
  stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp)

private theorem stableSchur_indiscrete' (R : Type*) [CommRing R] (n : ℕ) :
    stableSchur R (Nat.Partition.indiscrete n) = stableHsymm R n :=
  stableSymmetricSubmodule_ext fun _ ↦ Subtype.ext (by simp)

@[simp] theorem frobeniusCharB_one (n : ℕ) :
    frobeniusCharB n 1 = inlX ℤ (DirectSum.of _ n (stableHsymm ℤ n)) := by
  rw [← of_irrepBipartition_indiscrete_empty n, frobeniusCharB_of_irrepBipartition, biSchur_def,
    stableSchur_indiscrete', stableSchur_ones_zero, of_stableSymmetricOne, inlX_apply]

@[simp] theorem frobeniusCharB_of_signRep (n : ℕ) :
    frobeniusCharB n (SplitK0.of (signRep n)) = inrY ℤ (DirectSum.of _ n (stableHsymm ℤ n)) := by
  rw [← of_irrepBipartition_empty_indiscrete n, frobeniusCharB_of_irrepBipartition, biSchur_def,
    stableSchur_ones_zero, stableSchur_indiscrete', of_stableSymmetricOne, inrY_apply]

@[simp] theorem frobeniusCharB_res_projPerm (n : ℕ) (u : repRing ℂ (Equiv.Perm (Fin n))) :
    frobeniusCharB n (repRingRes ℂ (projPerm n) u) = inlX ℤ (repRingFrobenius n u) := by
  refine eq_on_spechtBasis ((frobeniusCharB n).comp (repRingRes ℂ (projPerm n)).toAddMonoidHom)
    ((inlX ℤ).toAddMonoidHom.comp (repRingFrobenius n)) (fun lam ↦ ?_) u
  change frobeniusCharB n (repRingRes ℂ (projPerm n) (spechtRepRingBasis n lam)) =
    inlX ℤ (repRingFrobenius n (spechtRepRingBasis n lam))
  rw [spechtRepRingBasis_apply, ← of_irrepBipartition_empty_right,
    frobeniusCharB_of_irrepBipartition, repRingFrobenius_of_spechtModuleℂ, biSchur_def,
    stableSchur_ones_zero, of_stableSymmetricOne, inlX_apply]

private lemma frobeniusCharB_res_castEquiv_symm {m n : ℕ} (h : m = n)
    (x : repRing ℂ (Hyperoctahedral m)) :
    frobeniusCharB n (repRingRes ℂ (castEquiv h).symm.toMonoidHom x) = frobeniusCharB m x := by
  subst h; rw [castEquiv_rfl, repRingRes_refl_symm]

private lemma biSchurCoeff_frobeniusCharB_of_eq {a b n : ℕ} (h : a + b = n)
    (lam : a.Partition) (mu : b.Partition) (x : repRing ℂ (Hyperoctahedral n)) :
    ((biSchurCoeff ℤ lam mu (frobeniusCharB n x) : ℤ) : ℂ) =
      repRingPairing ℂ (Hyperoctahedral n) x (SplitK0.of (irrepBipartition h lam mu)) := by
  subst h; let _ := invCard (Hyperoctahedral (a + b))
  refine eq_on_irrepBasis ((Int.castAddHom ℂ).comp ((biSchurCoeff ℤ lam mu).toAddMonoidHom.comp
    (frobeniusCharB (a + b)))) ((repRingPairing ℂ (Hyperoctahedral (a + b))).flip
      (SplitK0.of (irrepBipartition rfl lam mu))) (fun p ↦ ?_) x
  change ((biSchurCoeff ℤ lam mu (frobeniusCharB _ (irrepBipartitionBasis _ p)) : ℤ) : ℂ) =
    repRingPairing ℂ (Hyperoctahedral (a + b)) (irrepBipartitionBasis (a + b) p)
      (SplitK0.of (irrepBipartition rfl lam mu))
  rw [frobeniusCharB_irrepBipartitionBasis, biSchurCoeff_biSchur, irrepBipartitionBasis_apply,
    repRingPairing_irrepBipartition]
  have hp : (⟨p.1.1, p.2.1⟩ : Σ k : ℕ, k.Partition) = ⟨a, lam⟩ ∧
      (⟨(a + b) - p.1.1, p.2.2⟩ : Σ k : ℕ, k.Partition) = ⟨b, mu⟩ ↔
      (⟨⟨p.1.1, p.2.1⟩, ⟨(a + b) - p.1.1, p.2.2⟩⟩ :
        (Σ k : ℕ, k.Partition) × (Σ k : ℕ, k.Partition)) = ⟨⟨a, lam⟩, ⟨b, mu⟩⟩ :=
    ⟨fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2, fun h12 ↦ ⟨congrArg Prod.fst h12, congrArg Prod.snd h12⟩⟩
  simp only [hp]; split_ifs with h <;> simp_all

private lemma biSchurCoeff_frobeniusCharB_of_ne {a b n : ℕ} (hne : a + b ≠ n)
    (lam : a.Partition) (mu : b.Partition) (x : repRing ℂ (Hyperoctahedral n)) :
    biSchurCoeff ℤ lam mu (frobeniusCharB n x) = 0 := by
  refine eq_on_irrepBasis ((biSchurCoeff ℤ lam mu).toAddMonoidHom.comp (frobeniusCharB n)) 0
    (fun p ↦ ?_) x
  change biSchurCoeff ℤ lam mu (frobeniusCharB n (irrepBipartitionBasis n p)) = 0
  rw [frobeniusCharB_irrepBipartitionBasis, biSchurCoeff_biSchur, ite_eq_right]
  rintro ⟨h1, h2⟩; have ha : p.1.1 = a := congrArg Sigma.fst h1
  have hb : n - p.1.1 = b := congrArg Sigma.fst h2
  have hp : p.1.1 + (n - p.1.1) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp p.1.2); omega
end DefinitionAndBasics

/-! ### Induction–restriction helpers and parabolic block induction (`eq:frob-bn-ind`) -/

section ParabolicBlockInduction

private lemma repRingCharacter_repRingInd_eq {G : Type*} [Group G] [Fintype G]
    (S : Subgroup G) [DecidablePred (· ∈ S)] (x : repRing ℂ S) (g : G) :
    repRingCharacter ℂ G (repRingInd ℂ S x) g = (Nat.card S : ℂ)⁻¹ * ∑ y : G,
      if hy : y⁻¹ * g * y ∈ S then repRingCharacter ℂ S x ⟨y⁻¹ * g * y, hy⟩ else 0 := by
  classical
  have hS : IsUnit (Nat.card S : ℂ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hf : repRingCharacter ℂ S x ∈ ClassFunction ℂ S := (show repRingCharacter ℂ S x =
    ↑(repRingToClassFunction ℂ S x) from funext fun s ↦ (coe_repRingToClassFunction_apply x s).symm)
    ▸ (repRingToClassFunction ℂ S x).2
  rw [repRingCharacter_repRingInd, Subgroup.indClassFun_eq_natCard_inv_mul_sum S hS hf]
  congr 2; funext y; by_cases h : y⁻¹ * g * y ∈ S <;> simp [h]

private def subgroupProdEquiv {G L : Type*} [Group G] [Group L]
    (H : Subgroup G) (K : Subgroup L) : ↥(H.prod K) ≃* H × K :=
  ⟨⟨fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩), fun p ↦ ⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩

private lemma repRingInd_prod_equiv {A₁ A₂ G₁ G₂ : Type*} [Group A₁] [Group A₂]
    [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} {H₁₂ : Subgroup (G₁ × G₂)}
    (e₁ : A₁ ≃* H₁) (e₂ : A₂ ≃* H₂) (e₁₂ : A₁ × A₂ ≃* H₁₂)
    (hcompat : ∀ a₁ a₂, (e₁₂ (a₁, a₂) : G₁ × G₂) = ((e₁ a₁ : G₁), (e₂ a₂ : G₂)))
    (u : repRing ℂ A₁) (v : repRing ℂ A₂) :
    repRingExternalProd (repRingInd ℂ H₁ (repRingRes ℂ e₁.symm.toMonoidHom u))
        (repRingInd ℂ H₂ (repRingRes ℂ e₂.symm.toMonoidHom v)) =
      repRingInd ℂ H₁₂ (repRingRes ℂ e₁₂.symm.toMonoidHom (repRingExternalProd u v)) := by
  classical
  let _ := Fintype.ofFinite G₁; let _ := Fintype.ofFinite G₂
  refine repRingToClassFunction_injective (Subtype.ext <| funext fun ⟨g, l⟩ ↦ ?_)
  rw [coe_repRingToClassFunction_apply, repRingExternalProd_def, map_mul, Pi.mul_apply,
    repRingCharacter_repRingRes_apply, repRingCharacter_repRingRes_apply,
    show MonoidHom.fst G₁ G₂ (g, l) = g from rfl, show MonoidHom.snd G₁ G₂ (g, l) = l from rfl,
    repRingCharacter_repRingInd_eq, repRingCharacter_repRingInd_eq,
    coe_repRingToClassFunction_apply, repRingCharacter_repRingInd_eq,
    show (Nat.card H₁₂ : ℂ) = (Nat.card H₁ : ℂ) * (Nat.card H₂ : ℂ) by
      rw [← Nat.cast_mul, ← Nat.card_congr e₁.toEquiv, ← Nat.card_congr e₂.toEquiv,
        ← Nat.card_prod, Nat.card_congr e₁₂.toEquiv],
    mul_inv, mul_mul_mul_comm, Fintype.sum_prod_type, Finset.sum_mul]
  refine congrArg _ ?_; simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  have hmem {p₁ : G₁} {p₂ : G₂} : (p₁, p₂) ∈ H₁₂ ↔ p₁ ∈ H₁ ∧ p₂ ∈ H₂ := ⟨fun hp ↦ by
    have hc := hcompat (e₁₂.symm ⟨(p₁, p₂), hp⟩).1 (e₁₂.symm ⟨(p₁, p₂), hp⟩).2
    rw [Prod.mk.eta, MulEquiv.apply_symm_apply] at hc
    have hc1 : p₁ = (e₁ (e₁₂.symm ⟨(p₁, p₂), hp⟩).1 : G₁) := congrArg Prod.fst hc
    have hc2 : p₂ = (e₂ (e₁₂.symm ⟨(p₁, p₂), hp⟩).2 : G₂) := congrArg Prod.snd hc
    exact ⟨hc1 ▸ (e₁ _).2, hc2 ▸ (e₂ _).2⟩, fun ⟨h₁, h₂⟩ ↦ by
    have hc := hcompat (e₁.symm ⟨p₁, h₁⟩) (e₂.symm ⟨p₂, h₂⟩)
    rw [congrArg Subtype.val (e₁.apply_symm_apply _),
      congrArg Subtype.val (e₂.apply_symm_apply _)] at hc; exact hc ▸ (e₁₂ _).2⟩
  by_cases hx : x⁻¹ * g * x ∈ H₁
  · by_cases hy : y⁻¹ * l * y ∈ H₂
    · have hxy : (x, y)⁻¹ * (g, l) * (x, y) ∈ H₁₂ := hmem.mpr ⟨hx, hy⟩
      simp only [hx, hy, hxy, ↓reduceDIte, repRingCharacter_repRingRes_apply,
        repRingExternalProd_def, map_mul, Pi.mul_apply]
      have heq : e₁₂.symm ⟨(x, y)⁻¹ * (g, l) * (x, y), hxy⟩ =
          (e₁.symm ⟨x⁻¹ * g * x, hx⟩, e₂.symm ⟨y⁻¹ * l * y, hy⟩) := by
        rw [MulEquiv.symm_apply_eq]; apply Subtype.ext
        rw [hcompat, congrArg Subtype.val (e₁.apply_symm_apply _),
          congrArg Subtype.val (e₂.apply_symm_apply _)]; rfl
      rw [show e₁₂.symm.toMonoidHom ⟨_, hxy⟩ = e₁₂.symm ⟨_, hxy⟩ from rfl, heq]; rfl
    · simp [hy, mt hmem.mp fun h ↦ hy h.2]
  · simp [hx, mt hmem.mp fun h ↦ hx h.1]

private lemma repRingInd_equiv_conj {A₁ A₂ G₁ G₂ : Type*}
    [Group A₁] [Group A₂] [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} (e : G₁ ≃* G₂) (α : A₁ ≃* A₂)
    (e₁ : A₁ ≃* H₁) (e₂ : A₂ ≃* H₂) (hcompat : ∀ a, e (e₁ a : G₁) = (e₂ (α a) : G₂))
    (x : repRing ℂ A₁) :
    repRingRes ℂ e.symm.toMonoidHom (repRingInd ℂ H₁ (repRingRes ℂ e₁.symm.toMonoidHom x)) =
      repRingInd ℂ H₂ (repRingRes ℂ e₂.symm.toMonoidHom (repRingRes ℂ α.symm.toMonoidHom x)) := by
  classical
  let _ := Fintype.ofFinite G₁; let _ := Fintype.ofFinite G₂
  refine repRingToClassFunction_injective (Subtype.ext <| funext fun g₂ ↦ ?_)
  rw [coe_repRingToClassFunction_apply, repRingCharacter_repRingRes_apply,
    repRingCharacter_repRingInd_eq, coe_repRingToClassFunction_apply,
    repRingCharacter_repRingInd_eq, show Nat.card H₁ = Nat.card H₂ from (Nat.card_congr
      e₁.toEquiv).symm.trans ((Nat.card_congr α.toEquiv).trans (Nat.card_congr e₂.toEquiv)),
    ← e.toEquiv.sum_comp]
  refine congrArg _ (Finset.sum_congr rfl fun y _ ↦ ?_)
  simp only [MulEquiv.coe_toMonoidHom, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  have hmem : y⁻¹ * e.symm g₂ * y ∈ H₁ ↔ (e y)⁻¹ * g₂ * e y ∈ H₂ := ⟨fun hy ↦ by
    have hc := hcompat (e₁.symm ⟨_, hy⟩)
    rw [congrArg Subtype.val (e₁.apply_symm_apply _), map_mul, map_mul, map_inv,
      e.apply_symm_apply] at hc; exact hc ▸ (e₂ _).2, fun hy ↦ by
    have hc := hcompat (α.symm (e₂.symm ⟨_, hy⟩))
    rw [α.apply_symm_apply, congrArg Subtype.val (e₂.apply_symm_apply _)] at hc
    have h3 := e.symm_apply_eq.mpr hc.symm
    rw [map_mul, map_mul, map_inv, e.symm_apply_apply] at h3; exact h3 ▸ (e₁ _).2⟩
  by_cases hy : y⁻¹ * e.symm g₂ * y ∈ H₁
  · simp only [hy, hmem.mp hy, ↓reduceDIte, repRingCharacter_repRingRes_apply]
    refine (congrArg (repRingCharacter ℂ A₁ x) ((MulEquiv.symm_apply_eq α).mpr
      ((MulEquiv.symm_apply_eq e₂).mpr (Subtype.ext ?_)))).symm
    simpa [map_mul, map_inv] using hcompat (e₁.symm ⟨y⁻¹ * e.symm g₂ * y, hy⟩)
  · simp [hy, mt hmem.mpr hy]

private lemma repRingInd_equiv_comp {A B G : Type*} [Group A] [Group B] [Group G]
    [Finite B] [Finite G] {H₁ : Subgroup B} (e₁ : A ≃* H₁) {H₂ : Subgroup G}
    (e₂ : B ≃* H₂) {H₁₂ : Subgroup G} (e₁₂ : A ≃* H₁₂)
    (hcompat : ∀ a, (e₂ (e₁ a : B) : G) = (e₁₂ a : G)) (x : repRing ℂ A) :
    repRingInd ℂ H₂ (repRingRes ℂ e₂.symm.toMonoidHom
      (repRingInd ℂ H₁ (repRingRes ℂ e₁.symm.toMonoidHom x))) =
      repRingInd ℂ H₁₂ (repRingRes ℂ e₁₂.symm.toMonoidHom x) := by
  let _ := Fintype.ofFinite B; let _ := Fintype.ofFinite H₂
  let K' : Subgroup H₂ := H₁.comap e₂.symm.toMonoidHom
  let e' : A ≃* K' := ⟨⟨fun a ↦ ⟨e₂ (e₁ a : B), by simp [K', (e₁ a).2]⟩,
    fun y ↦ e₁.symm ⟨e₂.symm y.1, y.2⟩, fun _ ↦ by simp, fun _ ↦ Subtype.ext (by simp)⟩,
    fun _ _ ↦ Subtype.ext (by simp)⟩
  have h1 := repRingInd_equiv_conj e₂ (MulEquiv.refl A) e₁ e' (fun _ ↦ rfl) x
  rw [repRingRes_refl_symm] at h1
  rw [h1, repRingInd_map_subtype K', ← RingHom.comp_apply, ← repRingRes_comp]
  let e'' := e'.trans (K'.equivMapOfInjective H₂.subtype H₂.subtype_injective)
  rw [show e'.symm.toMonoidHom.comp (K'.equivMapOfInjective H₂.subtype
    H₂.subtype_injective).symm.toMonoidHom = e''.symm.toMonoidHom from rfl]
  have h2 := repRingInd_equiv_conj (MulEquiv.refl G) (MulEquiv.refl A) e'' e₁₂ hcompat x
  rwa [repRingRes_refl_symm, repRingRes_refl_symm] at h2

private lemma repRingInd_blockSubgroup_res_projPerm (a b : ℕ)
    (u : repRing ℂ (Equiv.Perm (Fin a))) (v : repRing ℂ (Equiv.Perm (Fin b))) :
    repRingInd ℂ (blockSubgroup a b) (repRingRes ℂ (blockRangeEquiv a b).symm.toMonoidHom
      (repRingExternalProd (repRingRes ℂ (projPerm a) u) (repRingRes ℂ (projPerm b) v))) =
    repRingRes ℂ (projPerm (a + b)) (repRingInd ℂ (Equiv.Perm.finBlockSubgroup a b)
      (repRingRes ℂ (Equiv.Perm.finSumPermRangeEquiv a b).symm.toMonoidHom
        (repRingExternalProd u v))) := by
  classical
  refine repRingToClassFunction_injective (Subtype.ext <| funext fun g ↦ ?_)
  rw [coe_repRingToClassFunction_apply, coe_repRingToClassFunction_apply,
    repRingCharacter_repRingRes_apply, repRingCharacter_repRingInd_eq,
    repRingCharacter_repRingInd_eq, natCard_blockSubgroup, Equiv.Perm.natCard_finBlockSubgroup,
    ← SemidirectProduct.equivProd.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  have hterm (w : Equiv.Perm (Fin (a + b))) (f : Fin (a + b) → Equiv.Perm Bool) :
      (if hx : (SemidirectProduct.equivProd.symm (f, w))⁻¹ * g *
          (SemidirectProduct.equivProd.symm (f, w)) ∈ blockSubgroup a b then
        repRingCharacter ℂ (blockSubgroup a b) (repRingRes ℂ (blockRangeEquiv a b).symm.toMonoidHom
          (repRingExternalProd (repRingRes ℂ (projPerm a) u) (repRingRes ℂ (projPerm b) v)))
          ⟨_, hx⟩ else 0) =
      if hw : w⁻¹ * projPerm (a + b) g * w ∈ Equiv.Perm.finBlockSubgroup a b then
        repRingCharacter ℂ (Equiv.Perm.finBlockSubgroup a b) (repRingRes ℂ
          (Equiv.Perm.finSumPermRangeEquiv a b).symm.toMonoidHom (repRingExternalProd u v))
          ⟨_, hw⟩ else 0 := by
    let y : Hyperoctahedral (a + b) := SemidirectProduct.equivProd.symm (f, w)
    have hr : (y⁻¹ * g * y).right = w⁻¹ * projPerm (a + b) g * w := by simp [y, projPerm_apply]
    have hiff : y⁻¹ * g * y ∈ blockSubgroup a b ↔
        w⁻¹ * projPerm (a + b) g * w ∈ Equiv.Perm.finBlockSubgroup a b := by
      rw [mem_blockSubgroup_iff_right, hr]
    by_cases hw : w⁻¹ * projPerm (a + b) g * w ∈ Equiv.Perm.finBlockSubgroup a b
    · have hx := hiff.mpr hw
      simp only [hw, ↓reduceDIte, repRingCharacter_repRingRes_apply, repRingExternalProd_def,
        map_mul, Pi.mul_apply]
      have hpr : (projPerm a ((blockRangeEquiv a b).symm ⟨_, hx⟩).1,
            projPerm b ((blockRangeEquiv a b).symm ⟨_, hx⟩).2) =
          (Equiv.Perm.finSumPermRangeEquiv a b).symm ⟨_, hw⟩ := by
        rw [eq_comm, (Equiv.Perm.finSumPermRangeEquiv a b).symm_apply_eq]
        have hblk :=
          (congrArg SemidirectProduct.right (coe_blockRangeEquiv_symm_apply ⟨_, hx⟩)).trans hr
        rw [right_blockHom] at hblk; apply Subtype.ext
        rw [Equiv.Perm.coe_finSumPermRangeEquiv_apply]; simpa only [projPerm_apply] using hblk.symm
      rw [dite_eq_left hx, show (Equiv.Perm.finSumPermRangeEquiv a b).symm.toMonoidHom ⟨_, hw⟩ =
        (Equiv.Perm.finSumPermRangeEquiv a b).symm ⟨_, hw⟩ from rfl, ← hpr]; rfl
    · rw [dite_eq_right hw, dite_eq_right (mt hiff.mp hw)]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    show Fintype.card (Equiv.Perm Bool) = 2 by decide, nsmul_eq_mul, ← Finset.mul_sum]
  have h2 : (2 : ℂ) ^ (a + b) ≠ 0 := pow_ne_zero _ (by norm_num)
  push_cast; rw [pow_add]; field_simp [h2]

private def wreathCongr {m n : ℕ} (e : Fin m ≃ Fin n) : Hyperoctahedral m ≃* Hyperoctahedral n :=
  ⟨⟨fun g ↦ ⟨g.left ∘ e.symm, e.permCongr g.right⟩, fun g ↦ ⟨g.left ∘ e, e.symm.permCongr g.right⟩,
    fun _ ↦ SemidirectProduct.ext (funext fun _ ↦ by simp) (Equiv.ext fun _ ↦ by simp),
    fun _ ↦ SemidirectProduct.ext (funext fun _ ↦ by simp) (Equiv.ext fun _ ↦ by simp)⟩,
    fun _ _ ↦ SemidirectProduct.ext (funext fun _ ↦ by
      simp only [TauCeti.PermutationWreathProduct.mul_left, Function.comp_apply,
        Equiv.Perm.smul_def, Equiv.Perm.coe_inv]; congr 1; simp [Equiv.permCongr_def])
      (Equiv.ext fun _ ↦ by simp)⟩

private lemma repRingRes_wreathCongr_symm {m n : ℕ} (e : Fin m ≃ Fin n) (h : m = n)
    (x : repRing ℂ (Hyperoctahedral m)) :
    repRingRes ℂ (wreathCongr e).symm.toMonoidHom x =
      repRingRes ℂ (castEquiv h).symm.toMonoidHom x := by
  subst h; let σ : Equiv.Perm (Fin m) := e
  have hcomp : (wreathCongr e).symm.toMonoidHom =
      (castEquiv rfl).symm.toMonoidHom.comp (MulAut.conj (inclPerm m σ)⁻¹ : _ →* _) := by
    ext g : 1; refine SemidirectProduct.ext (funext fun _ ↦ ?_) (Equiv.ext fun _ ↦ ?_) <;>
      simp [castEquiv_rfl, wreathCongr, TauCeti.PermutationWreathProduct.mul_left,
        SemidirectProduct.mul_right, Equiv.Perm.smul_def, σ]
  rw [hcomp, repRingRes_comp, RingHom.comp_apply, repRingRes_conj_apply]

private def fourSwapEquiv (a₁ b₁ a₂ b₂ : ℕ) :
    Fin ((a₁ + b₁) + (a₂ + b₂)) ≃ Fin ((a₁ + a₂) + (b₁ + b₂)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
    ((Equiv.sumSumSumComm _ _ _ _).trans
      ((Equiv.sumCongr finSumFinEquiv finSumFinEquiv).trans finSumFinEquiv)))

private lemma fourSwapEquiv_blockHom {a₁ b₁ a₂ b₂ : ℕ}
    (x₁ : Hyperoctahedral a₁) (y₁ : Hyperoctahedral b₁)
    (x₂ : Hyperoctahedral a₂) (y₂ : Hyperoctahedral b₂) :
    wreathCongr (fourSwapEquiv a₁ b₁ a₂ b₂)
        (blockHom (a₁ + b₁) (a₂ + b₂) (blockHom a₁ b₁ (x₁, y₁), blockHom a₂ b₂ (x₂, y₂))) =
      blockHom (a₁ + a₂) (b₁ + b₂) (blockHom a₁ a₂ (x₁, x₂), blockHom b₁ b₂ (y₁, y₂)) := by
  let e := fourSwapEquiv a₁ b₁ a₂ b₂
  refine SemidirectProduct.ext (funext fun i ↦ ?_) (Equiv.ext fun i ↦ ?_) <;>
    (obtain ⟨j, rfl⟩ := e.surjective i; try rw [show (wreathCongr e _).left _ = _ from rfl]) <;>
    [change (blockHom (a₁ + b₁) (a₂ + b₂) _).left (e.symm (e j)) = _;
     change e ((blockHom (a₁ + b₁) (a₂ + b₂) _).right (e.symm (e j))) = _] <;>
    rw [e.symm_apply_apply] <;>
    (induction j using Fin.addCases with
    | left j => induction j using Fin.addCases <;> simp [e, fourSwapEquiv, right_blockHom]
    | right j => induction j using Fin.addCases <;> simp [e, fourSwapEquiv, right_blockHom])

private def mulEquivProdProdProdComm (A B C D : Type*) [Mul A] [Mul B] [Mul C] [Mul D] :
    (A × B) × (C × D) ≃* (A × C) × (B × D) := ⟨Equiv.prodProdProdComm A B C D, fun _ _ ↦ rfl⟩

private lemma splitK0_of_irrepBipartition_add {a b : ℕ} (lam : a.Partition) (mu : b.Partition) :
    (SplitK0.of (irrepBipartition rfl lam mu) : repRing ℂ (Hyperoctahedral (a + b))) =
      repRingInd ℂ (blockSubgroup a b) (repRingRes ℂ (blockRangeEquiv a b).symm.toMonoidHom
        (repRingExternalProd (repRingRes ℂ (projPerm a) (SplitK0.of (spechtModuleℂ lam)))
          (repRingRes ℂ (projPerm b) (SplitK0.of (spechtModuleℂ mu)) *
            SplitK0.of (signRep b)))) := by
  rw [irrepBipartition_def, ← repRingRes_of, castEquiv_rfl, repRingRes_refl_symm, ← repRingInd_of]
  congr 1; refine repRingToClassFunction_injective <| Subtype.ext <| funext fun g ↦ ?_
  simp only [coe_repRingToClassFunction_apply, repRingCharacter_of, irrepBlockRep_character,
    repRingCharacter_repRingRes_apply, repRingExternalProd_def, map_mul, Pi.mul_apply,
    character_signRep_apply, projPerm_apply]; rfl

private lemma outerInd_specht_eval {a₁ a₂ : ℕ} (lam₁ : a₁.Partition) (lam₂ : a₂.Partition) :
    let V := repRingInd ℂ (Equiv.Perm.finBlockSubgroup a₁ a₂)
      (repRingRes ℂ (Equiv.Perm.finSumPermRangeEquiv a₁ a₂).symm.toMonoidHom
        (repRingExternalProd (SplitK0.of (spechtModuleℂ lam₁)) (SplitK0.of (spechtModuleℂ lam₂))))
    DirectSum.of (fun k ↦ stableSymmetricSubmodule ℤ k) a₁ (stableSchur ℤ lam₁) *
        DirectSum.of (fun k ↦ stableSymmetricSubmodule ℤ k) a₂ (stableSchur ℤ lam₂) =
      ∑ nu : (a₁ + a₂).Partition, ((spechtRepRingBasis (a₁ + a₂)).repr V nu) •
        DirectSum.of _ (a₁ + a₂) (stableSchur ℤ nu) := by
  intro V
  rw [← repRingFrobenius_of_spechtModuleℂ a₁ lam₁, ← repRingFrobenius_of_spechtModuleℂ a₂ lam₂,
    ← repRingFrobenius_outerIndProd]
  change repRingFrobenius (a₁ + a₂) V = _
  conv_lhs => rw [← (spechtRepRingBasis (a₁ + a₂)).sum_repr V, map_sum]
  simp_rw [map_zsmul, spechtRepRingBasis_apply, repRingFrobenius_of_spechtModuleℂ]

private lemma frobeniusCharB_blockInd_add_basis {a₁ b₁ m₁ a₂ b₂ m₂ : ℕ}
    (h₁ : a₁ + b₁ = m₁) (h₂ : a₂ + b₂ = m₂)
    (lam₁ : a₁.Partition) (mu₁ : b₁.Partition) (lam₂ : a₂.Partition) (mu₂ : b₂.Partition) :
    frobeniusCharB (m₁ + m₂) (repRingInd ℂ (blockSubgroup m₁ m₂)
        (repRingRes ℂ (blockRangeEquiv m₁ m₂).symm.toMonoidHom
          (repRingExternalProd (SplitK0.of (irrepBipartition h₁ lam₁ mu₁))
            (SplitK0.of (irrepBipartition h₂ lam₂ mu₂))))) =
      biSchur ℤ lam₁ mu₁ * biSchur ℤ lam₂ mu₂ := by
  subst h₁ h₂
  let V₁ := repRingInd ℂ (Equiv.Perm.finBlockSubgroup a₁ a₂) (repRingRes ℂ
    (Equiv.Perm.finSumPermRangeEquiv a₁ a₂).symm.toMonoidHom
    (repRingExternalProd (SplitK0.of (spechtModuleℂ lam₁)) (SplitK0.of (spechtModuleℂ lam₂))))
  let V₂ := repRingInd ℂ (Equiv.Perm.finBlockSubgroup b₁ b₂) (repRingRes ℂ
    (Equiv.Perm.finSumPermRangeEquiv b₁ b₂).symm.toMonoidHom
    (repRingExternalProd (SplitK0.of (spechtModuleℂ mu₁)) (SplitK0.of (spechtModuleℂ mu₂))))
  let U_a₁ := repRingRes ℂ (projPerm a₁) (SplitK0.of (spechtModuleℂ lam₁))
  let U_b₁ := repRingRes ℂ (projPerm b₁) (SplitK0.of (spechtModuleℂ mu₁)) * SplitK0.of (signRep b₁)
  let U_a₂ := repRingRes ℂ (projPerm a₂) (SplitK0.of (spechtModuleℂ lam₂))
  let U_b₂ := repRingRes ℂ (projPerm b₂) (SplitK0.of (spechtModuleℂ mu₂)) * SplitK0.of (signRep b₂)
  have hsgn : repRingExternalProd (SplitK0.of (signRep b₁)) (SplitK0.of (signRep b₂)) =
      repRingRes ℂ (blockRangeEquiv b₁ b₂).toMonoidHom
        (repRingRes ℂ (blockSubgroup b₁ b₂).subtype (SplitK0.of (signRep (b₁ + b₂)))) :=
    repRingToClassFunction_injective <| Subtype.ext <| funext fun ⟨_, _⟩ ↦ by
      simp [repRingExternalProd_def]
  have hW₁ := repRingInd_blockSubgroup_res_projPerm a₁ a₂
    (SplitK0.of (spechtModuleℂ lam₁)) (SplitK0.of (spechtModuleℂ lam₂))
  have hW₂ : repRingInd ℂ (blockSubgroup b₁ b₂)
        (repRingRes ℂ (blockRangeEquiv b₁ b₂).symm.toMonoidHom (repRingExternalProd U_b₁ U_b₂)) =
      repRingRes ℂ (projPerm (b₁ + b₂)) V₂ * SplitK0.of (signRep (b₁ + b₂)) := by
    rw [show repRingExternalProd U_b₁ U_b₂ =
        repRingExternalProd (repRingRes ℂ (projPerm b₁) (SplitK0.of (spechtModuleℂ mu₁)))
          (repRingRes ℂ (projPerm b₂) (SplitK0.of (spechtModuleℂ mu₂))) *
          repRingExternalProd (SplitK0.of (signRep b₁)) (SplitK0.of (signRep b₂)) by
        simp only [U_b₁, U_b₂, repRingExternalProd_def, map_mul]; ring,
      hsgn, map_mul, ← RingHom.comp_apply, ← repRingRes_comp,
      show (blockRangeEquiv b₁ b₂).toMonoidHom.comp (blockRangeEquiv b₁ b₂).symm.toMonoidHom =
        MonoidHom.id _ from MonoidHom.ext fun g ↦ (blockRangeEquiv b₁ b₂).apply_symm_apply g,
      repRingRes_id, RingHom.id_apply, repRingInd_mul_repRingRes,
      repRingInd_blockSubgroup_res_projPerm b₁ b₂]
  let e := fourSwapEquiv a₁ b₁ a₂ b₂
  have hmn : (a₁ + a₂) + (b₁ + b₂) = (a₁ + b₁) + (a₂ + b₂) := by omega
  let ψ := (blockHom (a₁ + b₁) (a₂ + b₂)).comp ((blockHom a₁ b₁).prodMap (blockHom a₂ b₂))
  have hψ : Function.Injective ψ := (blockHom_injective _ _).comp
    ((blockHom_injective a₁ b₁).prodMap (blockHom_injective a₂ b₂))
  let ψ' := (blockHom (a₁ + a₂) (b₁ + b₂)).comp ((blockHom a₁ a₂).prodMap (blockHom b₁ b₂))
  have hψ' : Function.Injective ψ' := (blockHom_injective _ _).comp
    ((blockHom_injective a₁ a₂).prodMap (blockHom_injective b₁ b₂))
  let eProd := ((blockRangeEquiv a₁ b₁).prodCongr (blockRangeEquiv a₂ b₂)).trans
    (subgroupProdEquiv _ _).symm
  let eProd' := ((blockRangeEquiv a₁ a₂).prodCongr (blockRangeEquiv b₁ b₂)).trans
    (subgroupProdEquiv _ _).symm
  let hα := mulEquivProdProdProdComm (Hyperoctahedral a₁) (Hyperoctahedral b₁)
    (Hyperoctahedral a₂) (Hyperoctahedral b₂)
  have h4res : repRingRes ℂ hα.symm.toMonoidHom
      (repRingExternalProd (repRingExternalProd U_a₁ U_b₁) (repRingExternalProd U_a₂ U_b₂)) =
      repRingExternalProd (repRingExternalProd U_a₁ U_a₂) (repRingExternalProd U_b₁ U_b₂) :=
    repRingToClassFunction_injective <| Subtype.ext <| funext fun ⟨⟨x₁, x₂⟩, ⟨y₁, y₂⟩⟩ ↦ by
      simp only [coe_repRingToClassFunction_apply, repRingCharacter_repRingRes_apply,
        repRingExternalProd_def, map_mul, Pi.mul_apply]
      change repRingCharacter ℂ _ U_a₁ x₁ * repRingCharacter ℂ _ U_b₁ y₁ *
          (repRingCharacter ℂ _ U_a₂ x₂ * repRingCharacter ℂ _ U_b₂ y₂) =
        repRingCharacter ℂ _ U_a₁ x₁ * repRingCharacter ℂ _ U_a₂ x₂ *
          (repRingCharacter ℂ _ U_b₁ y₁ * repRingCharacter ℂ _ U_b₂ y₂); ring
  have hbridge : repRingRes ℂ (wreathCongr e).symm.toMonoidHom
      (repRingInd ℂ (blockSubgroup (a₁ + b₁) (a₂ + b₂))
        (repRingRes ℂ (blockRangeEquiv (a₁ + b₁) (a₂ + b₂)).symm.toMonoidHom
          (repRingExternalProd (SplitK0.of (irrepBipartition rfl lam₁ mu₁))
            (SplitK0.of (irrepBipartition rfl lam₂ mu₂))))) =
      repRingInd ℂ (blockSubgroup (a₁ + a₂) (b₁ + b₂))
        (repRingRes ℂ (blockRangeEquiv (a₁ + a₂) (b₁ + b₂)).symm.toMonoidHom
          (repRingExternalProd (repRingRes ℂ (projPerm (a₁ + a₂)) V₁)
            (repRingRes ℂ (projPerm (b₁ + b₂)) V₂ * SplitK0.of (signRep (b₁ + b₂))))) := by
    rw [splitK0_of_irrepBipartition_add lam₁ mu₁, splitK0_of_irrepBipartition_add lam₂ mu₂,
      repRingInd_prod_equiv (blockRangeEquiv a₁ b₁) (blockRangeEquiv a₂ b₂) eProd (fun _ _ ↦ rfl),
      repRingInd_equiv_comp eProd (blockRangeEquiv (a₁ + b₁) (a₂ + b₂)) (MonoidHom.ofInjective hψ)
        (fun ⟨_, _⟩ ↦ by
          simp [eProd, subgroupProdEquiv, MulEquiv.prodCongr, coe_blockRangeEquiv_apply]; rfl),
      repRingInd_equiv_conj (wreathCongr e) hα (MonoidHom.ofInjective hψ)
        (MonoidHom.ofInjective hψ') (fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ ↦ fourSwapEquiv_blockHom x₁ y₁ x₂ y₂),
      h4res, ← hW₁, ← hW₂,
      repRingInd_prod_equiv (blockRangeEquiv a₁ a₂) (blockRangeEquiv b₁ b₂) eProd' (fun _ _ ↦ rfl),
      repRingInd_equiv_comp eProd' (blockRangeEquiv (a₁ + a₂) (b₁ + b₂)) (MonoidHom.ofInjective hψ')
        (fun ⟨_, _⟩ ↦ by
          simp [eProd', subgroupProdEquiv, MulEquiv.prodCongr, coe_blockRangeEquiv_apply]; rfl)]
  have hV₁ : V₁ = ∑ nu : (a₁ + a₂).Partition,
      ((spechtRepRingBasis (a₁ + a₂)).repr V₁ nu) • SplitK0.of (spechtModuleℂ nu) := by
    simpa [spechtRepRingBasis_apply] using ((spechtRepRingBasis (a₁ + a₂)).sum_repr V₁).symm
  have hV₂ : V₂ = ∑ kappa : (b₁ + b₂).Partition,
      ((spechtRepRingBasis (b₁ + b₂)).repr V₂ kappa) • SplitK0.of (spechtModuleℂ kappa) := by
    simpa [spechtRepRingBasis_apply] using ((spechtRepRingBasis (b₁ + b₂)).sum_repr V₂).symm
  have hR_eval : repRingInd ℂ (blockSubgroup (a₁ + a₂) (b₁ + b₂))
        (repRingRes ℂ (blockRangeEquiv (a₁ + a₂) (b₁ + b₂)).symm.toMonoidHom
          (repRingExternalProd (repRingRes ℂ (projPerm (a₁ + a₂)) V₁)
            (repRingRes ℂ (projPerm (b₁ + b₂)) V₂ * SplitK0.of (signRep (b₁ + b₂))))) =
      ∑ nu : (a₁ + a₂).Partition, ∑ kappa : (b₁ + b₂).Partition,
        ((spechtRepRingBasis (a₁ + a₂)).repr V₁ nu *
          (spechtRepRingBasis (b₁ + b₂)).repr V₂ kappa) •
            SplitK0.of (irrepBipartition rfl nu kappa) := by
    conv_lhs => rw [hV₁, hV₂]
    rw [repRingExternalProd_def]
    simp_rw [map_sum, map_zsmul, Finset.sum_mul, map_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun nu _ ↦ Finset.sum_congr rfl fun kappa _ ↦ ?_
    simp only [map_zsmul, smul_mul_assoc, mul_smul_comm, smul_smul, ← repRingExternalProd_def,
      ← splitK0_of_irrepBipartition_add, mul_comm ((spechtRepRingBasis _).repr V₂ kappa)]
  rw [← frobeniusCharB_res_castEquiv_symm hmn.symm, ← repRingRes_wreathCongr_symm e hmn.symm,
    hbridge, hR_eval, map_sum]
  simp_rw [map_sum, map_zsmul, frobeniusCharB_of_irrepBipartition, biSchur_def,
    Algebra.TensorProduct.tmul_mul_tmul, outerInd_specht_eval, TensorProduct.sum_tmul,
    TensorProduct.tmul_sum, TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul]; rfl

/-- **Parabolic block induction compatibility `(eq:frob-bn-ind)`** in `BiSym ℤ`: for `a + b = n`,
inducing `x ⊠ y` from `blockSubgroup a b` to `Hyperoctahedral n` maps to
`frobeniusCharB a x * frobeniusCharB b y`. -/
theorem frobeniusCharB_blockInd {a b n : ℕ} (h : a + b = n)
    (x : repRing ℂ (Hyperoctahedral a)) (y : repRing ℂ (Hyperoctahedral b)) :
    frobeniusCharB n (repRingRes ℂ (castEquiv h).symm.toMonoidHom
      (repRingInd ℂ (blockSubgroup a b)
        (repRingRes ℂ (blockRangeEquiv a b).symm.toMonoidHom (repRingExternalProd x y)))) =
      frobeniusCharB a x * frobeniusCharB b y := by
  subst h; rw [castEquiv_rfl, repRingRes_refl_symm]
  have hy (p : BipartitionOf a) : frobeniusCharB (a + b) (repRingInd ℂ (blockSubgroup a b)
      (repRingRes ℂ (blockRangeEquiv a b).symm.toMonoidHom (repRingExternalProd
        (irrepBipartitionBasis a p) y))) =
      frobeniusCharB a (irrepBipartitionBasis a p) * frobeniusCharB b y := by
    refine eq_on_irrepBasis ((frobeniusCharB (a + b)).comp ((repRingInd ℂ (blockSubgroup a b)).comp
      ((repRingRes ℂ (blockRangeEquiv a b).symm.toMonoidHom).toAddMonoidHom.comp
        (AddMonoidHom.mk' (fun v ↦ repRingExternalProd (irrepBipartitionBasis a p) v) fun _ _ ↦
          by simp [repRingExternalProd_def, mul_add]))))
      ((AddMonoidHom.mulLeft (frobeniusCharB a (irrepBipartitionBasis a p))).comp
        (frobeniusCharB b)) (fun q ↦ ?_) y
    change frobeniusCharB (a + b) (repRingInd ℂ (blockSubgroup a b) (repRingRes ℂ
      (blockRangeEquiv a b).symm.toMonoidHom (repRingExternalProd (irrepBipartitionBasis a p)
        (irrepBipartitionBasis b q)))) =
      frobeniusCharB a (irrepBipartitionBasis a p) * frobeniusCharB b (irrepBipartitionBasis b q)
    rw [irrepBipartitionBasis_apply, irrepBipartitionBasis_apply,
      frobeniusCharB_of_irrepBipartition, frobeniusCharB_of_irrepBipartition]
    exact frobeniusCharB_blockInd_add_basis (Nat.add_sub_of_le (Nat.lt_succ_iff.mp p.1.2))
      (Nat.add_sub_of_le (Nat.lt_succ_iff.mp q.1.2)) p.2.1 p.2.2 q.2.1 q.2.2
  exact eq_on_irrepBasis ((frobeniusCharB (a + b)).comp ((repRingInd ℂ (blockSubgroup a b)).comp
    ((repRingRes ℂ (blockRangeEquiv a b).symm.toMonoidHom).toAddMonoidHom.comp
      (AddMonoidHom.mk' (fun u ↦ repRingExternalProd u y) fun _ _ ↦
        by simp [repRingExternalProd_def, add_mul]))))
    ((AddMonoidHom.mulRight (frobeniusCharB b y)).comp (frobeniusCharB a)) hy x

/-- Additive-index specialization of `Hyperoctahedral.frobeniusCharB_blockInd`. -/
theorem frobeniusCharB_blockInd_add {a b : ℕ}
    (x : repRing ℂ (Hyperoctahedral a)) (y : repRing ℂ (Hyperoctahedral b)) :
    frobeniusCharB (a + b) (repRingInd ℂ (blockSubgroup a b)
        (repRingRes ℂ (blockRangeEquiv a b).symm.toMonoidHom (repRingExternalProd x y))) =
      frobeniusCharB a x * frobeniusCharB b y := by simpa using frobeniusCharB_blockInd rfl x y
end ParabolicBlockInduction

/-! ### Restriction to $\mathfrak{S}_n$, induction from $\mathfrak{S}_n$, and mixed induction -/

section SymmetricRestrictionAndInduction

private lemma repRingRes_inclPerm_irrepBipartition {a b : ℕ}
    (lam : a.Partition) (mu : b.Partition) :
    repRingRes ℂ (inclPerm (a + b)) (SplitK0.of (irrepBipartition rfl lam mu)) =
      repRingInd ℂ (Equiv.Perm.finBlockSubgroup a b) (repRingRes ℂ
        (Equiv.Perm.finSumPermRangeEquiv a b).symm.toMonoidHom (repRingExternalProd
          (SplitK0.of (spechtModuleℂ lam)) (SplitK0.of (spechtModuleℂ mu)))) := by
  classical
  let H := blockSubgroup a b; let K := permSubgroup (a + b)
  let _ : Fintype (DoubleCoset.Quotient (K : Set (Hyperoctahedral (a + b)))
    (H : Set (Hyperoctahedral (a + b)))) := Fintype.ofFinite _
  have huniq (D : DoubleCoset.Quotient (K : Set (Hyperoctahedral (a + b)))
      (H : Set (Hyperoctahedral (a + b)))) : DoubleCoset.mk K H 1 = D :=
    Quotient.inductionOn' D fun g ↦ by
      have hg : g ∈ (⊤ : Set (Hyperoctahedral (a + b))) := Set.mem_univ g
      rw [← permSubgroup_mul_blockSubgroup a b] at hg
      obtain ⟨k, hk, h, hh, hkh⟩ := Set.mem_mul.mp hg
      exact (DoubleCoset.eq.mpr ⟨k⁻¹, inv_mem hk, h⁻¹, inv_mem hh, by simp [← hkh]⟩).symm
  have hB : (SplitK0.of (irrepBipartition rfl lam mu) : repRing ℂ (Hyperoctahedral (a + b))) =
      repRingInd ℂ H (SplitK0.of (irrepBlockRep lam mu)) := by
    rw [irrepBipartition_def, ← repRingRes_of, castEquiv_rfl, repRingRes_refl_symm, ← repRingInd_of]
  have hmackey : repRingRes ℂ K.subtype (repRingInd ℂ H (SplitK0.of (irrepBlockRep lam mu))) =
      repRingInd ℂ ((mackeySubgroup 1 H K).subgroupOf K)
        (repRingRes ℂ (mackeyToH 1 H K) (SplitK0.of (irrepBlockRep lam mu))) := by
    rw [repRingRes_repRingInd_mackey H K (fun _ ↦ 1) huniq,
      Finset.sum_eq_single (DoubleCoset.mk K H 1), repRingMackeySummand_apply]
    · exact fun D _ hne ↦ absurd (huniq D).symm hne
    · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
  have hincl : inclPerm (a + b) = K.subtype.comp (permSubgroupEquiv (a + b)).toMonoidHom :=
    MonoidHom.ext fun σ ↦ by simp [coe_permSubgroupEquiv_apply]
  rw [hB, hincl, repRingRes_comp, RingHom.comp_apply, hmackey]
  have hsub : ((mackeySubgroup 1 H K).subgroupOf K).comap (permSubgroupEquiv (a + b)).toMonoidHom =
      Equiv.Perm.finBlockSubgroup a b := by
    ext σ; simp only [Subgroup.mem_comap, Subgroup.mem_subgroupOf, mem_mackeySubgroup_iff,
      MulEquiv.coe_toMonoidHom, coe_permSubgroupEquiv_apply, mul_one, inv_one, one_mul,
      inclPerm_mem_permSubgroup, true_and, H, K]; simp [mem_blockSubgroup_iff_right]
  let e₁ : Equiv.Perm (Fin a) × Equiv.Perm (Fin b) ≃* ↥((mackeySubgroup 1 H K).subgroupOf K) :=
    ⟨⟨fun p ↦ ⟨permSubgroupEquiv (a + b) (Equiv.Perm.finSumPerm p.1 p.2), by
        simpa [← hsub] using Equiv.Perm.finSumPerm_mem_finBlockSubgroup p.1 p.2⟩,
      fun x ↦ (Equiv.Perm.finSumPermRangeEquiv a b).symm ⟨(permSubgroupEquiv (a + b)).symm x.1, by
        rw [← hsub, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
        exact x.2⟩, fun _ ↦ by simp, fun _ ↦ Subtype.ext (by
        dsimp; rw [Equiv.Perm.coe_finSumPermRangeEquiv_symm_apply, MulEquiv.apply_symm_apply])⟩,
      fun p q ↦ Subtype.ext (by
        dsimp; rw [← Equiv.Perm.coe_finSumPermRangeEquiv_apply a b (p.1 * q.1, p.2 * q.2),
          show (p.1 * q.1, p.2 * q.2) = p * q from rfl, map_mul, Subgroup.coe_mul,
          Equiv.Perm.coe_finSumPermRangeEquiv_apply, Equiv.Perm.coe_finSumPermRangeEquiv_apply,
          map_mul])⟩
  have hx_eq : repRingRes ℂ (mackeyToH 1 H K) (SplitK0.of (irrepBlockRep lam mu)) =
      repRingRes ℂ e₁.symm.toMonoidHom (repRingExternalProd
        (SplitK0.of (spechtModuleℂ lam)) (SplitK0.of (spechtModuleℂ mu))) := by
    refine repRingToClassFunction_injective <| Subtype.ext <| funext fun x ↦ ?_
    have hval : (mackeyToH 1 H K x : Hyperoctahedral (a + b)) =
        inclPerm (a + b) ((permSubgroupEquiv (a + b)).symm x.1) := by
      rw [coe_mackeyToH_apply, ← coe_permSubgroupEquiv_apply, MulEquiv.apply_symm_apply]; simp
    have hblk : (blockRangeEquiv a b).symm (mackeyToH 1 H K x) =
        (inclPerm a (e₁.symm x).1, inclPerm b (e₁.symm x).2) := by
      rw [MulEquiv.symm_apply_eq]; apply Subtype.ext
      rw [coe_blockRangeEquiv_apply, hval, blockHom_inclPerm]; congr 1
      exact (Equiv.Perm.coe_finSumPermRangeEquiv_symm_apply a b
        ⟨(permSubgroupEquiv (a + b)).symm x.1, by
          rw [← hsub, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
          exact x.2⟩).symm
    simp only [coe_repRingToClassFunction_apply, repRingCharacter_repRingRes_apply,
      repRingCharacter_of, repRingExternalProd_def, map_mul, Pi.mul_apply]
    rw [irrepBlockRep_character, hblk]; simp
  rw [hx_eq]; simpa only [MulEquiv.symm_symm, MulEquiv.refl_symm,
    show (MulEquiv.refl (Equiv.Perm (Fin a) × Equiv.Perm (Fin b))).toMonoidHom = MonoidHom.id _
      from rfl, repRingRes_id, RingHom.id_apply] using
    repRingInd_equiv_conj (permSubgroupEquiv (a + b)).symm (MulEquiv.refl _) e₁
      (Equiv.Perm.finSumPermRangeEquiv a b) (fun p ↦ by
        dsimp [e₁]; rw [MulEquiv.symm_apply_apply, Equiv.Perm.coe_finSumPermRangeEquiv_apply])
      (repRingExternalProd (SplitK0.of (spechtModuleℂ lam)) (SplitK0.of (spechtModuleℂ mu)))

private lemma repRingFrobenius_res_inclPerm_irrep {a b n : ℕ} (h : a + b = n)
    (lam : a.Partition) (mu : b.Partition) :
    repRingFrobenius n (repRingRes ℂ (inclPerm n) (SplitK0.of (irrepBipartition h lam mu))) =
      evalYEqX ℤ (biSchur ℤ lam mu) := by
  subst h; rw [repRingRes_inclPerm_irrepBipartition, repRingFrobenius_outerIndProd,
    repRingFrobenius_of_spechtModuleℂ, repRingFrobenius_of_spechtModuleℂ, biSchur_def,
    evalYEqX_tmul]

/-- **Restriction from $\mathcal{B}_n$ to $\mathfrak{S}_n$**: under `inclPerm n`, `frobeniusCharB`
coalesces alphabets via $Y \mapsto X$. -/
theorem repRingFrobenius_res_inclPerm (n : ℕ) (x : repRing ℂ (Hyperoctahedral n)) :
    repRingFrobenius n (repRingRes ℂ (inclPerm n) x) = evalYEqX ℤ (frobeniusCharB n x) := by
  refine eq_on_irrepBasis ((repRingFrobenius n).comp (repRingRes ℂ (inclPerm n)).toAddMonoidHom)
    ((evalYEqX ℤ).toAddMonoidHom.comp (frobeniusCharB n)) (fun p ↦ ?_) x
  change repRingFrobenius n (repRingRes ℂ (inclPerm n) (irrepBipartitionBasis n p)) =
    evalYEqX ℤ (frobeniusCharB n (irrepBipartitionBasis n p))
  rw [irrepBipartitionBasis_apply, frobeniusCharB_of_irrepBipartition]
  exact repRingFrobenius_res_inclPerm_irrep (Nat.add_sub_of_le (Nat.lt_succ_iff.mp p.1.2))
    p.2.1 p.2.2

private lemma directSum_of_eq_of_eq {M : ℕ → Type*} [∀ i, AddCommMonoid (M i)]
    {i j : ℕ} (h : i = j) (x : M i) : (DirectSum.of M i x : DirectSum ℕ M) j = h ▸ x := by
  subst h; simp

private lemma repr_stableSkewSchur_eq {b : ℕ} {eta outer : YoungDiagram}
    (hle : eta ≤ outer) (hbe : outer.card - eta.card = b) (mu : b.Partition) :
    (stableSchurBasis ℤ b).repr (hbe ▸ stableSkewSchur ℤ eta outer) mu =
      (Nat.card (LRTableau eta outer (YoungDiagram.ofPartition mu)) : ℤ) := by
  subst hbe; exact stableSchurBasis_repr_stableSkewSchur hle mu

private lemma biSchurCoeff_addXY_stableSchur {a b n : ℕ} (lam : a.Partition) (mu : b.Partition)
    (nu : n.Partition) :
    biSchurCoeff ℤ lam mu (addXY ℤ (DirectSum.of _ n (stableSchur ℤ nu))) = if a + b = n then
      (Nat.card (LRTableau (YoungDiagram.ofPartition lam) (YoungDiagram.ofPartition nu)
        (YoungDiagram.ofPartition mu)) : ℤ) else 0 := by
  classical
  rw [addXY_of_stableSchur, map_sum]
  have hterm (eta : YoungDiagram) (heta : eta ∈ (YoungDiagram.ofPartition nu).subdiagrams) :
      biSchurCoeff ℤ lam mu ((DirectSum.of _ eta.card (stableSchur ℤ (shapePartition eta)) :
          SymmetricFunction ℤ) ⊗ₜ[ℤ] DirectSum.of _ ((YoungDiagram.ofPartition nu).card -
            eta.card) (stableSkewSchur ℤ eta (YoungDiagram.ofPartition nu))) =
        if eta = YoungDiagram.ofPartition lam ∧ (YoungDiagram.ofPartition nu).card - eta.card = b
        then (Nat.card (LRTableau eta (YoungDiagram.ofPartition nu)
          (YoungDiagram.ofPartition mu)) : ℤ) else 0 := by
    rw [biSchurCoeff_tmul]
    by_cases hc : eta.card = a
    · have hL : (stableSchurBasis ℤ a).repr ((DirectSum.of (fun m ↦ stableSymmetricSubmodule ℤ m)
          eta.card (stableSchur ℤ (shapePartition eta)) : SymmetricFunction ℤ) a) lam =
          if eta = YoungDiagram.ofPartition lam then 1 else 0 := by
        subst hc; rw [DirectSum.of_eq_same, ← stableSchurBasis_apply, Module.Basis.repr_self,
          Finsupp.single_apply]
        exact if_congr ⟨fun h ↦ by rw [← h, ofPartition_shapePartition],
          fun h ↦ YoungDiagram.ofPartition_injective ((ofPartition_shapePartition eta).trans h)⟩
          rfl rfl
      by_cases hbe : (YoungDiagram.ofPartition nu).card - eta.card = b
      · rw [hL, directSum_of_eq_of_eq hbe,
          repr_stableSkewSchur_eq (YoungDiagram.mem_subdiagrams.mp heta) hbe mu]
        split_ifs with h1 h2 <;> simp_all
      · rw [DirectSum.of_eq_of_ne _ b _ (Ne.symm hbe), (stableSchurBasis ℤ b).repr.map_zero,
          Finsupp.zero_apply, mul_zero, eq_comm, ite_eq_right_iff]
        exact fun h ↦ absurd h.2 hbe
    · rw [DirectSum.of_eq_of_ne _ a _ (Ne.symm hc), (stableSchurBasis ℤ a).repr.map_zero,
        Finsupp.zero_apply, zero_mul, eq_comm, ite_eq_right_iff]
      exact fun h ↦ absurd (by rw [h.1, YoungDiagram.card_ofPartition]) hc
  rw [Finset.sum_congr rfl hterm]
  by_cases hsum : a + b = n
  · rw [ite_eq_left hsum]
    by_cases hle : YoungDiagram.ofPartition lam ≤ YoungDiagram.ofPartition nu
    · rw [Finset.sum_eq_single (YoungDiagram.ofPartition lam)]
      · exact ite_eq_left ⟨rfl, by simp only [YoungDiagram.card_ofPartition]; omega⟩
      · exact fun _ _ hne ↦ by rw [ite_eq_right_iff]; exact fun h ↦ absurd h.1 hne
      · exact fun hnot ↦ absurd (YoungDiagram.mem_subdiagrams.mpr hle) hnot
    · rw [Finset.sum_eq_zero fun _ heta ↦ by
        rw [ite_eq_right_iff]; exact fun h ↦
          absurd (h.1 ▸ YoungDiagram.mem_subdiagrams.mp heta) hle]
      exact (@Nat.card_of_isEmpty _ (isEmpty_lrTableau_of_not_le hle)).symm ▸ rfl
  · rw [ite_eq_right hsum]; refine Finset.sum_eq_zero fun eta heta ↦ ?_
    rw [ite_eq_right_iff]; rintro ⟨h1, h2⟩
    have hcard : (YoungDiagram.ofPartition lam).card ≤ (YoungDiagram.ofPartition nu).card :=
      Finset.card_le_card (YoungDiagram.cells_subset_iff.mpr
        (h1 ▸ YoungDiagram.mem_subdiagrams.mp heta))
    rw [h1, YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition] at h2
    rw [YoungDiagram.card_ofPartition, YoungDiagram.card_ofPartition] at hcard
    exact absurd (by omega) hsum

/-- **Induction from $\mathfrak{S}_n$ to $\mathcal{B}_n$ `(eq:frob-sn-to-bn)`**:
$\mathrm{ch}_B(\mathrm{Ind}_{\mathfrak{S}_n}^{\mathcal{B}_n} u) = \mathrm{ch}(u)[X + Y]$. -/
theorem frobeniusCharB_ind_permSubgroup (n : ℕ) (u : repRing ℂ (Equiv.Perm (Fin n))) :
    frobeniusCharB n (repRingInd ℂ (permSubgroup n)
        (repRingRes ℂ (permSubgroupEquiv n).symm.toMonoidHom u)) =
      addXY ℤ (repRingFrobenius n u) := by
  refine eq_on_spechtBasis ((frobeniusCharB n).comp ((repRingInd ℂ (permSubgroup n)).comp
    (repRingRes ℂ (permSubgroupEquiv n).symm.toMonoidHom).toAddMonoidHom))
    ((addXY ℤ).toAddMonoidHom.comp (repRingFrobenius n)) (fun nu ↦ ?_) u
  change frobeniusCharB n (repRingInd ℂ (permSubgroup n)
      (repRingRes ℂ (permSubgroupEquiv n).symm.toMonoidHom (spechtRepRingBasis n nu))) =
    addXY ℤ (repRingFrobenius n (spechtRepRingBasis n nu))
  rw [spechtRepRingBasis_apply, repRingFrobenius_of_spechtModuleℂ]
  refine ext_biSchurCoeff fun {a b} lam mu ↦ ?_; rw [biSchurCoeff_addXY_stableSchur lam mu nu]
  by_cases hsum : a + b = n
  · rw [ite_eq_left hsum]; apply Int.cast_injective (α := ℂ)
    let _ := invCard (Hyperoctahedral n); let _ := invCard (Equiv.Perm (Fin n))
    rw [biSchurCoeff_frobeniusCharB_of_eq hsum lam mu, repRingPairing_repRingInd_left,
      ← repRingPairing_repRingRes_mulEquiv (permSubgroupEquiv n),
      show repRingRes ℂ (permSubgroupEquiv n : _ →* _) (repRingRes ℂ (permSubgroup n).subtype
        (SplitK0.of (irrepBipartition hsum lam mu))) = repRingRes ℂ (inclPerm n)
        (SplitK0.of (irrepBipartition hsum lam mu)) from by
        rw [← RingHom.comp_apply, ← repRingRes_comp]; congr 2
        exact MonoidHom.ext fun σ ↦ by simp [coe_permSubgroupEquiv_apply],
      show repRingRes ℂ (permSubgroupEquiv n : _ →* _) (repRingRes ℂ
        (permSubgroupEquiv n).symm.toMonoidHom (SplitK0.of (spechtModuleℂ nu))) =
        SplitK0.of (spechtModuleℂ nu) from by rw [← RingHom.comp_apply, ← repRingRes_comp,
        show (permSubgroupEquiv n).symm.toMonoidHom.comp (permSubgroupEquiv n : _ →* _) =
          MonoidHom.id _ from by ext; simp, repRingRes_id, RingHom.id_apply]]
    subst hsum; rw [repRingRes_inclPerm_irrepBipartition]
    let Z := repRingInd ℂ (Equiv.Perm.finBlockSubgroup a b) (repRingRes ℂ
      (Equiv.Perm.finSumPermRangeEquiv a b).symm.toMonoidHom (repRingExternalProd
        (SplitK0.of (spechtModuleℂ lam)) (SplitK0.of (spechtModuleℂ mu))))
    have hZ : Z = ∑ kappa : (a + b).Partition,
        ((spechtRepRingBasis (a + b)).repr Z kappa) • SplitK0.of (spechtModuleℂ kappa) := by
      simpa [spechtRepRingBasis_apply] using ((spechtRepRingBasis (a + b)).sum_repr Z).symm
    have hpair : repRingPairing ℂ (Equiv.Perm (Fin (a + b))) (SplitK0.of (spechtModuleℂ nu)) Z =
        (((spechtRepRingBasis (a + b)).repr Z nu : ℤ) : ℂ) := by
      conv_lhs => rw [hZ]
      rw [map_sum, Finset.sum_eq_single nu, map_zsmul, repRingPairing_of_simple_self, zsmul_eq_mul,
        mul_one]
      · exact fun kappa _ hne ↦ by rw [map_zsmul, repRingPairing_of_simple_eq_zero _ _
          ⟨fun iso ↦ hne ((spechtModuleℂ_iso_iff _ _).mp ⟨iso⟩).symm⟩, zsmul_zero]
      · exact fun hnot ↦ absurd (Finset.mem_univ nu) hnot
    have hFrob : (spechtRepRingBasis (a + b)).repr Z nu = (Nat.card (LRTableau
        (YoungDiagram.ofPartition lam) (YoungDiagram.ofPartition nu)
        (YoungDiagram.ofPartition mu)) : ℤ) := by
      have hFZ : repRingFrobenius (a + b) Z =
          DirectSum.of _ a (stableSchur ℤ lam) * DirectSum.of _ b (stableSchur ℤ mu) := by
        simpa [Z] using repRingFrobenius_outerIndProd
          (SplitK0.of (spechtModuleℂ lam)) (SplitK0.of (spechtModuleℂ mu))
      have hlr : diagramSchurPoly (a + b) ℤ (YoungDiagram.ofPartition lam) *
            diagramSchurPoly (a + b) ℤ (YoungDiagram.ofPartition mu) =
          ∑ kappa : (a + b).Partition, Nat.card (LRTableau (YoungDiagram.ofPartition lam)
            (YoungDiagram.ofPartition kappa) (YoungDiagram.ofPartition mu)) •
              diagramSchurPoly (a + b) ℤ (YoungDiagram.ofPartition kappa) := by
        have hc : (YoungDiagram.ofPartition lam).card + (YoungDiagram.ofPartition mu).card =
            a + b := by simp [YoungDiagram.card_ofPartition]
        have h := diagramSchurPoly_mul_diagramSchurPoly_eq_sum_natCard_lrTableau
          (N := a + b) (R := ℤ) (YoungDiagram.ofPartition lam) (YoungDiagram.ofPartition mu)
        generalize (YoungDiagram.ofPartition lam).card + (YoungDiagram.ofPartition mu).card =
          k at h hc; subst hc; exact h
      have hspec := congrArg (SymmetricFunction.specialization ℤ (a + b)) hFZ
      rw [map_mul, SymmetricFunction.specialization_of, SymmetricFunction.specialization_of,
        coe_stableSymmetricProj_stableSchur, coe_stableSymmetricProj_stableSchur,
        schurPoly_eq_rename, rename_diagramSchurPoly, schurPoly_eq_rename, rename_diagramSchurPoly,
        hlr] at hspec
      have hFZ2 : repRingFrobenius (a + b) Z = ∑ kappa : (a + b).Partition,
          ((spechtRepRingBasis (a + b)).repr Z kappa) •
            DirectSum.of _ (a + b) (stableSchur ℤ kappa) := by
        conv_lhs => rw [hZ, map_sum]
        simp_rw [map_zsmul, repRingFrobenius_of_spechtModuleℂ]
      have hspec2 := congrArg (SymmetricFunction.specialization ℤ (a + b)) hFZ2
      rw [map_sum] at hspec2; simp_rw [map_zsmul, SymmetricFunction.specialization_of,
        coe_stableSymmetricProj_stableSchur, schurPoly_eq_rename, rename_diagramSchurPoly] at hspec2
      have hds (kappa : (a + b).Partition) : diagramSchurPoly (a + b) ℤ
          (YoungDiagram.ofPartition kappa) = schurPoly (Fin (a + b)) ℤ kappa :=
        ((schurPoly_eq_rename kappa).trans (rename_diagramSchurPoly _ _)).symm
      have hdiff : ∑ kappa : (a + b).Partition, ((spechtRepRingBasis (a + b)).repr Z kappa -
          (Nat.card (LRTableau (YoungDiagram.ofPartition lam) (YoungDiagram.ofPartition kappa)
            (YoungDiagram.ofPartition mu)) : ℤ)) • schurPoly (Fin (a + b)) ℤ kappa = 0 := by
        simp_rw [← hds, sub_smul, Finset.sum_sub_distrib, natCast_zsmul]
        exact sub_eq_zero.mpr (hspec2.symm.trans hspec)
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp
        (linearIndependent_schurPoly (σ := Fin (a + b)) (R := ℤ) (by simp)) _ hdiff nu)
    rw [hpair, hFrob, Int.cast_natCast]
  · rw [ite_eq_right hsum, biSchurCoeff_frobeniusCharB_of_ne hsum]

/-- **Mixed subgroup induction compatibility (`lem:ind-sk-bn-k`)**: for `a + b = n`, inducing
`u ⊠ v` from `symBlockSubgroup a b` to `Hyperoctahedral n` maps under `frobeniusCharB` to
`addXY ℤ (repRingFrobenius a u) * frobeniusCharB b v`. -/
theorem frobeniusCharB_symBlockInd {a b n : ℕ} (h : a + b = n)
    (u : repRing ℂ (Equiv.Perm (Fin a))) (v : repRing ℂ (Hyperoctahedral b)) :
    frobeniusCharB n (repRingRes ℂ (castEquiv h).symm.toMonoidHom
      (repRingInd ℂ (symBlockSubgroup a b)
        (repRingRes ℂ (symBlockRangeEquiv a b).symm.toMonoidHom (repRingExternalProd u v)))) =
      addXY ℤ (repRingFrobenius a u) * frobeniusCharB b v := by
  subst h; rw [castEquiv_rfl, repRingRes_refl_symm]
  let eTop : Hyperoctahedral b ≃* ↥(⊤ : Subgroup (Hyperoctahedral b)) := Subgroup.topEquiv.symm
  let eProd : Equiv.Perm (Fin a) × Hyperoctahedral b ≃* ↥((permSubgroup a).prod ⊤) :=
    ⟨⟨fun p ↦ ⟨(inclPerm a p.1, p.2), inclPerm_mem_permSubgroup p.1, trivial⟩,
      fun x ↦ ((permSubgroupEquiv a).symm ⟨x.1.1, x.2.1⟩, x.1.2), fun _ ↦ by simp,
      fun ⟨⟨_, _⟩, h1, _⟩ ↦ Subtype.ext <| Prod.ext (SemidirectProduct.ext (by
        simp only [permSubgroupEquiv_symm_apply, left_inclPerm]
        exact (mem_permSubgroup_iff.mp h1).symm) (by simp)) rfl⟩,
      fun _ _ ↦ Subtype.ext (Prod.ext (map_mul (inclPerm a) _ _) rfl)⟩
  have h1 : repRingInd ℂ ((permSubgroup a).prod ⊤)
        (repRingRes ℂ eProd.symm.toMonoidHom (repRingExternalProd u v)) = repRingExternalProd
        (repRingInd ℂ (permSubgroup a)
          (repRingRes ℂ (permSubgroupEquiv a).symm.toMonoidHom u)) v := by
    rw [← repRingInd_prod_equiv (permSubgroupEquiv a) eTop eProd (fun _ _ ↦ by simp [eProd]; rfl)
      u v, show repRingInd ℂ (⊤ : Subgroup (Hyperoctahedral b))
      (repRingRes ℂ eTop.symm.toMonoidHom v) = v from repRingInd_top_repRingRes v]
  rw [← frobeniusCharB_ind_permSubgroup a u, ← frobeniusCharB_blockInd_add, ← h1]
  exact congrArg (frobeniusCharB (a + b)) (repRingInd_equiv_comp eProd (blockRangeEquiv a b)
    (symBlockRangeEquiv a b) (fun ⟨_, _⟩ ↦ by
      rw [coe_blockRangeEquiv_apply, coe_symBlockRangeEquiv_apply, symBlockHom_apply]; rfl) _).symm

/-- Additive-index specialization of `Hyperoctahedral.frobeniusCharB_symBlockInd`. -/
theorem frobeniusCharB_symBlockInd_add {a b : ℕ}
    (u : repRing ℂ (Equiv.Perm (Fin a))) (v : repRing ℂ (Hyperoctahedral b)) :
    frobeniusCharB (a + b) (repRingInd ℂ (symBlockSubgroup a b)
        (repRingRes ℂ (symBlockRangeEquiv a b).symm.toMonoidHom (repRingExternalProd u v))) =
      addXY ℤ (repRingFrobenius a u) * frobeniusCharB b v := by
  simpa using frobeniusCharB_symBlockInd rfl u v
end SymmetricRestrictionAndInduction

/-! ### Honesty, multiplicity-freeness, and induced log-concavity -/

section HonestyAndMultiplicityFreeness
/-- On `repRing ℂ (Hyperoctahedral n)`, honesty is equivalent to bi-Schur positivity of
`frobeniusCharB n x`. -/
theorem isHonestRep_iff_isBiSchurPositive {n : ℕ} {x : repRing ℂ (Hyperoctahedral n)} :
    IsHonestRep x ↔ IsBiSchurPositive (frobeniusCharB n x) := by
  let _ := invCard (Hyperoctahedral n)
  rw [isBiSchurPositive_iff]; refine ⟨fun hx a b lam mu ↦ ?_, fun hpos ↦ ?_⟩
  · obtain ⟨V, hV⟩ := isHonestRep_iff.mp hx
    by_cases hsum : a + b = n
    · have hcast : ((biSchurCoeff ℤ lam mu (frobeniusCharB n x) : ℤ) : ℂ) =
          (Module.finrank ℂ (irrepBipartition hsum lam mu ⟶ V) : ℂ) := by
        rw [biSchurCoeff_frobeniusCharB_of_eq hsum lam mu, ← hV, repRingPairing_of_of_eq_finrank]
      exact Int.cast_injective hcast ▸ Int.natCast_nonneg _
    · rw [biSchurCoeff_frobeniusCharB_of_ne hsum]
  · have hx : x = ∑ p : BipartitionOf n,
        (biSchurCoeff ℤ p.2.1 p.2.2 (frobeniusCharB n x)).toNat • irrepBipartitionBasis n p := by
      conv_lhs => rw [← (irrepBipartitionBasis n).sum_repr x]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hp : (irrepBipartitionBasis n).repr x p = biSchurCoeff ℤ p.2.1 p.2.2
          (frobeniusCharB n x) := by
        have hch := congrArg (biSchurCoeff ℤ p.2.1 p.2.2) (by
          conv_lhs => rw [← (irrepBipartitionBasis n).sum_repr x] : frobeniusCharB n x = _)
        simp only [map_sum, map_zsmul, frobeniusCharB_irrepBipartitionBasis,
          biSchurCoeff_biSchur] at hch
        rw [Finset.sum_eq_single p] at hch
        · simpa using hch.symm
        · intro q _ hqp
          have hne : ¬ ((⟨q.1.1, q.2.1⟩ : Σ k : ℕ, k.Partition) = ⟨p.1.1, p.2.1⟩ ∧
              (⟨n - q.1.1, q.2.2⟩ : Σ k : ℕ, k.Partition) = ⟨n - p.1.1, p.2.2⟩) :=
            fun ⟨h1, h2⟩ ↦ hqp <| by
              have hk : q.1 = p.1 := Fin.ext (congrArg Sigma.fst h1)
              obtain ⟨⟨k, _⟩, lq, rq⟩ := q; obtain ⟨⟨k', _⟩, lp, rp⟩ := p; dsimp only at hk
              cases hk; cases (Sigma.mk.inj_iff.mp h1).2.eq
              cases (Sigma.mk.inj_iff.mp h2).2.eq; rfl
          rw [ite_eq_right hne, zsmul_zero]
        · exact fun hnot ↦ absurd (Finset.mem_univ p) hnot
      rw [hp, ← natCast_zsmul, Int.toNat_of_nonneg (hpos p.2.1 p.2.2)]
    rw [hx]; exact isHonestRep_sum _ fun p _ ↦
      isHonestRep_nsmul _ (by rw [irrepBipartitionBasis_apply]; exact isHonestRep_of _)

/-- On `repRing ℂ (Hyperoctahedral n)`, multiplicity-freeness is equivalent to every bi-Schur
coefficient of `frobeniusCharB n x` belonging to `{0, 1}`. -/
theorem isMultiplicityFree_iff_biSchurCoeff {n : ℕ} {x : repRing ℂ (Hyperoctahedral n)} :
    IsMultiplicityFree x ↔ ∀ ⦃a b : ℕ⦄ (lam : a.Partition) (mu : b.Partition),
      biSchurCoeff ℤ lam mu (frobeniusCharB n x) = 0 ∨
        biSchurCoeff ℤ lam mu (frobeniusCharB n x) = 1 := by
  let _ := invCard (Hyperoctahedral n)
  rw [isMultiplicityFree_iff]; refine ⟨fun ⟨_, hmf⟩ a b lam mu ↦ ?_, fun h01 ↦ ?_⟩
  · by_cases hsum : a + b = n
    · have hpair := hmf (irrepBipartition hsum lam mu)
      rw [← biSchurCoeff_frobeniusCharB_of_eq hsum lam mu] at hpair
      rcases hpair with h | h <;> [exact Or.inl (Int.cast_injective (α := ℂ) (by simpa using h));
        exact Or.inr (Int.cast_injective (α := ℂ) (by simpa using h))]
    · exact Or.inl (biSchurCoeff_frobeniusCharB_of_ne hsum lam mu x)
  · refine ⟨isHonestRep_iff_isBiSchurPositive.mpr (isBiSchurPositive_iff.mpr fun _ _ lam mu ↦ ?_),
      fun V _ ↦ ?_⟩
    · rcases h01 lam mu with h | h <;> omega
    · obtain ⟨p, hp⟩ := (bipartitionEquivSimpleClasses n).surjective (SimpleClasses.classOf V)
      rw [bipartitionEquivSimpleClasses_apply] at hp
      have hiso := (SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp hp.symm
      rw [SplitK0.of_congr hiso.some, ← biSchurCoeff_frobeniusCharB_of_eq
        (Nat.add_sub_of_le (Nat.lt_succ_iff.mp p.1.2)) p.2.1 p.2.2 x]
      rcases h01 p.2.1 p.2.2 with h | h <;> simp [h]
end HonestyAndMultiplicityFreeness

end Hyperoctahedral

namespace RepresentationRing

open TauCeti

/-- A sequence `(V_k)_{k ≥ 0}` in `repRing k W` is **induced log-concave** with respect to
`(G, H, φ)` if for every `i ≥ 1`, $\mathrm{Ind}_H^G(\varphi^*(V_i \boxtimes V_i)) -
\mathrm{Ind}_H^G(\varphi^*(V_{i-1} \boxtimes V_{i+1}))$ is honest (`def:ilc-bn`). -/
def IsInducedLogConcave (G : Type*) [Group G] (H : Subgroup G) [H.FiniteIndex]
    {W k : Type*} [Group W] [Field k] (φ : H →* W × W) (V : ℕ → repRing k W) : Prop :=
  ∀ i : ℕ, 1 ≤ i → IsHonestRep (repRingInd k H (repRingRes k φ (repRingExternalProd (V i) (V i))) -
    repRingInd k H (repRingRes k φ (repRingExternalProd (V (i - 1)) (V (i + 1)))))

theorem isInducedLogConcave_def (G : Type*) [Group G] (H : Subgroup G) [H.FiniteIndex]
    {W k : Type*} [Group W] [Field k] (φ : H →* W × W) (V : ℕ → repRing k W) :
    IsInducedLogConcave G H φ V ↔ ∀ i : ℕ, 1 ≤ i → IsHonestRep (repRingInd k H (repRingRes k φ
      (repRingExternalProd (V i) (V i))) - repRingInd k H (repRingRes k φ
        (repRingExternalProd (V (i - 1)) (V (i + 1))))) := Iff.rfl

theorem isInducedLogConcave_iff {G : Type*} [Group G] {H : Subgroup G} [H.FiniteIndex]
    {W k : Type*} [Group W] [Field k] {φ : H →* W × W} {V : ℕ → repRing k W} :
    IsInducedLogConcave G H φ V ↔ ∀ i : ℕ, 1 ≤ i → IsHonestRep (repRingInd k H (repRingRes k φ
      (repRingExternalProd (V i) (V i))) - repRingInd k H (repRingRes k φ
        (repRingExternalProd (V (i - 1)) (V (i + 1))))) := Iff.rfl

/-- A sequence `(V_k)_{k ≥ 0}` in `repRing k W` is **strongly induced log-concave** with respect to
`(G, H, φ)` if for all `1 ≤ i ≤ j`, $\mathrm{Ind}_H^G(\varphi^*(V_i \boxtimes V_j)) -
\mathrm{Ind}_H^G(\varphi^*(V_{i-1} \boxtimes V_{j+1}))$ is honest (`def:ilc-bn`). -/
def IsStronglyInducedLogConcave (G : Type*) [Group G] (H : Subgroup G) [H.FiniteIndex]
    {W k : Type*} [Group W] [Field k] (φ : H →* W × W) (V : ℕ → repRing k W) : Prop :=
  ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → IsHonestRep
    (repRingInd k H (repRingRes k φ (repRingExternalProd (V i) (V j))) -
      repRingInd k H (repRingRes k φ (repRingExternalProd (V (i - 1)) (V (j + 1)))))

theorem isStronglyInducedLogConcave_def (G : Type*) [Group G] (H : Subgroup G) [H.FiniteIndex]
    {W k : Type*} [Group W] [Field k] (φ : H →* W × W) (V : ℕ → repRing k W) :
    IsStronglyInducedLogConcave G H φ V ↔ ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → IsHonestRep
      (repRingInd k H (repRingRes k φ (repRingExternalProd (V i) (V j))) - repRingInd k H
        (repRingRes k φ (repRingExternalProd (V (i - 1)) (V (j + 1))))) := Iff.rfl

theorem isStronglyInducedLogConcave_iff {G : Type*} [Group G] {H : Subgroup G} [H.FiniteIndex]
    {W k : Type*} [Group W] [Field k] {φ : H →* W × W} {V : ℕ → repRing k W} :
    IsStronglyInducedLogConcave G H φ V ↔ ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → IsHonestRep
      (repRingInd k H (repRingRes k φ (repRingExternalProd (V i) (V j))) - repRingInd k H
        (repRingRes k φ (repRingExternalProd (V (i - 1)) (V (j + 1))))) := Iff.rfl

/-- Strong induced log-concavity implies induced log-concavity (take `j = i`). -/
theorem IsStronglyInducedLogConcave.isInducedLogConcave {G : Type*} [Group G] {H : Subgroup G}
    [H.FiniteIndex] {W k : Type*} [Group W] [Field k] {φ : H →* W × W} {V : ℕ → repRing k W}
    (h : IsStronglyInducedLogConcave G H φ V) : IsInducedLogConcave G H φ V :=
  fun _ hi ↦ h hi le_rfl

end RepresentationRing

namespace Hyperoctahedral

open TauCeti TauCeti.SymmetricFunction RepresentationRing

/-- **Bi-Schur characterization of hyperoctahedral induced log-concavity `(eq:ilc-schur)`**. -/
theorem isInducedLogConcave_iff_isBiSchurPositive (n : ℕ)
    (V : ℕ → repRing ℂ (Hyperoctahedral n)) :
    IsInducedLogConcave (Hyperoctahedral (n + n)) (blockSubgroup n n)
        (blockRangeEquiv n n).symm.toMonoidHom V ↔
      ∀ i : ℕ, 1 ≤ i → IsBiSchurPositive (frobeniusCharB n (V i) * frobeniusCharB n (V i) -
        frobeniusCharB n (V (i - 1)) * frobeniusCharB n (V (i + 1))) :=
  forall₂_congr fun _ _ ↦ by
    rw [isHonestRep_iff_isBiSchurPositive, map_sub, frobeniusCharB_blockInd_add,
      frobeniusCharB_blockInd_add]

/-- **Bi-Schur characterization of hyperoctahedral strong induced log-concavity
`(eq:ilc-schur)`**. -/
theorem isStronglyInducedLogConcave_iff_isBiSchurPositive (n : ℕ)
    (V : ℕ → repRing ℂ (Hyperoctahedral n)) :
    IsStronglyInducedLogConcave (Hyperoctahedral (n + n)) (blockSubgroup n n)
        (blockRangeEquiv n n).symm.toMonoidHom V ↔
      ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → IsBiSchurPositive (frobeniusCharB n (V i) *
        frobeniusCharB n (V j) - frobeniusCharB n (V (i - 1)) * frobeniusCharB n (V (j + 1))) :=
  forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ by
    rw [isHonestRep_iff_isBiSchurPositive, map_sub, frobeniusCharB_blockInd_add,
      frobeniusCharB_blockInd_add]

section Witnesses
/-- Non-vacuity witness on `Hyperoctahedral 1`: a strongly induced log-concave sequence `V` with
`frobeniusCharB 1 (V 1) ≠ 0`, and an honest sequence `W` that is not induced log-concave. -/
private theorem hyperoctahedral_one_ilc_witnesses :
    (∃ V : ℕ → repRing ℂ (Hyperoctahedral 1),
        Nontrivial (repRing ℂ (Hyperoctahedral 1)) ∧ frobeniusCharB 1 (V 1) ≠ 0 ∧
        IsStronglyInducedLogConcave (Hyperoctahedral (1 + 1)) (blockSubgroup 1 1)
          (blockRangeEquiv 1 1).symm.toMonoidHom V) ∧
      (∃ W : ℕ → repRing ℂ (Hyperoctahedral 1), (∀ k, IsHonestRep (W k)) ∧
        ¬ IsInducedLogConcave (Hyperoctahedral (1 + 1)) (blockSubgroup 1 1)
          (blockRangeEquiv 1 1).symm.toMonoidHom W) := by
  let V : ℕ → repRing ℂ (Hyperoctahedral 1) := fun k ↦ if k ≤ 1 then 1 else 0
  let W : ℕ → repRing ℂ (Hyperoctahedral 1) := fun k ↦ if k = 1 then 0 else if k ≤ 2 then 1 else 0
  refine ⟨⟨V, inferInstance, ?_, ?_⟩, ⟨W, fun k ↦ ?_, ?_⟩⟩
  · intro h0; have h1 := congrArg (evalYEqX ℤ) h0
    rw [show evalYEqX ℤ (frobeniusCharB 1 (V 1)) = DirectSum.of _ 1 (stableHsymm ℤ 1) by
      simp [V, frobeniusCharB_one], map_zero] at h1
    have hspec := congrArg (SymmetricFunction.specialization ℤ 1) h1
    rw [SymmetricFunction.specialization_of, coe_stableSymmetricProj_stableHsymm, map_zero] at hspec
    simpa using congrArg (MvPolynomial.eval (fun _ : Fin 1 ↦ (1 : ℤ))) hspec
  · rw [isStronglyInducedLogConcave_iff]; intro i j hi hij
    rcases eq_or_lt_of_le hi with rfl | hi2
    · rcases eq_or_lt_of_le hij with rfl | hj2
      · have h2 : V 2 = 0 := by simp [V]
        have h1 : V 1 = 1 := by simp [V]
        rw [h1, h2, show repRingExternalProd (V 0) (0 : repRing ℂ _) = 0 by
          simp [repRingExternalProd_def], map_zero, map_zero, sub_zero, show repRingExternalProd
            (1 : repRing ℂ _) (1 : repRing ℂ _) = 1 by simp [repRingExternalProd_def], map_one]
        exact isHonestRep_one.repRingInd _
      · simp [V, show ¬ j ≤ 1 by omega, show ¬ j + 1 ≤ 1 by omega, repRingExternalProd_def]
    · simp [V, show ¬ i ≤ 1 by omega, show ¬ j + 1 ≤ 1 by omega, repRingExternalProd_def]
  · dsimp only [W]; split_ifs <;> simp
  · rw [isInducedLogConcave_iff]; intro hilc; obtain ⟨M, hM⟩ := isHonestRep_iff.mp (hilc 1 le_rfl)
    let _ := invCard (Hyperoctahedral (1 + 1))
    let _ := invCard (Hyperoctahedral 1 × Hyperoctahedral 1)
    have hpair := congrArg (fun x ↦ repRingPairing ℂ (Hyperoctahedral (1 + 1)) x 1) hM
    have hw1 : W 1 = 0 := by simp [W]
    have hw0 : W 0 = 1 := by simp [W]
    have hw2 : W 2 = 1 := by simp [W]
    have h2 : repRingPairing ℂ (Hyperoctahedral (1 + 1)) (repRingInd ℂ (blockSubgroup 1 1)
        (repRingRes ℂ (blockRangeEquiv 1 1).symm.toMonoidHom
          (repRingExternalProd (W 0) (W 2)))) 1 = 1 := by
      simp only [hw0, hw2, repRingPairing_repRingInd_left, repRingExternalProd_def, map_one,
        mul_one, ← repRingPairing_repRingRes_mulEquiv (blockRangeEquiv 1 1)]
      rw [SplitK0.one_def, repRingPairing_of_simple_self]
    rw [repRingPairing_of_one_eq_finrank_invariants, map_sub, AddMonoidHom.sub_apply, h2,
      repRingPairing_repRingInd_left, hw1, show repRingExternalProd (0 : repRing ℂ _) 0 = 0 by
        simp [repRingExternalProd_def], map_zero, map_zero,
      show (0 : repRing ℂ ↥(blockSubgroup 1 1) →+ ℂ)
        (repRingRes ℂ (blockSubgroup 1 1).subtype 1) = 0 from rfl, zero_sub] at hpair
    have hre := congrArg Complex.re hpair
    simp only [Complex.natCast_re, Complex.neg_re, Complex.one_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℂ (Representation.invariants M.ρ))]
end Witnesses

end Hyperoctahedral

end PaperLib
