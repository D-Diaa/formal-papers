module

public import PaperLib.RepresentationTheory.PolynomialFunctor.CoinvariantSymmetric
public import PaperLib.RepresentationTheory.PolynomialFunctor.PlethysmConfig

import TauCeti.Data.Finsupp.Multiset
import TauCeti.Data.Sym.Basic

/-!
# Monomial Basis Isomorphisms, Veronese Splitting, and Plethysm Embeddings

For an index set $\iota$, a commutative ring $k$, and a free $k$-module $T$ with basis
$(b_i)_{i \in \iota}$, this module constructs the universe-polymorphic $k$-linear monomial basis
isomorphism $S^j_k(T) \simeq_k k^{(\mathcal{M}_j(\iota))}$ on coinvariant symmetric powers, deduces
the coordinate and module-level Veronese direct-sum decompositions
$S^n_k(k \oplus T) \simeq_k \bigoplus_{j = 0}^n S^j_k(T)$ with the hockey-stick binomial identity,
and embeds the plethysm weight space $W_k(\mu, d, n)$ and highest-weight submodule
$\mathrm{HW}_k(\mu, d, n)$ injectively into $S^d_k(S^n_k(k \oplus T))$.

## Main declarations

* `Representation.MonomialDeg`, `Representation.PaddedMonomialDeg`,
  `Representation.tupleToMonomialDeg`, `Representation.tupleToMonomialDeg_eq_iff_exists_perm`:
  degree-$j$ and padded degree-$n$ monomial exponent sets and permutation-fiber characterization.
* `Representation.CoinvariantSymPower.monomialBasisElem`,
  `Representation.CoinvariantSymPower.monomialEquiv`,
  `Representation.CoinvariantSymPower.monomialBasis`: $k$-linear monomial basis isomorphism and
  induced basis on $S^j_k(T)$.
* `Representation.sumUnitFinsuppEquiv`, `Representation.sumUnitMonomialDegEquiv`,
  `Representation.paddedMonomialDegEquiv`, `Representation.veroneseFinsuppEquiv`,
  `Representation.CoinvariantSymPower.veroneseEquiv`: coordinate and module-level Veronese
  direct-sum decompositions $S^n_k(k \oplus T) \simeq_k \bigoplus_{j = 0}^n S^j_k(T)$.
* `Representation.sum_range_choose_add_self`, `Representation.sum_choose_veronese_dim`:
  hockey-stick binomial identities for Veronese ranks.
* `YoungDiagram.tMonomialToPaddedMonomial`, `YoungDiagram.plethysmConfigToMonomialDeg`,
  `YoungDiagram.coinvariantSymPowerProdBasis`, `YoungDiagram.weightSpaceToPlethysm`,
  `YoungDiagram.hwToPlethysm`, `YoungDiagram.plethysmHWEquivRange`: injective $k$-linear plethysm
  embeddings of $W_k(\mu, d, n)$ and $\mathrm{HW}_k(\mu, d, n)$ into $S^d_k(S^n_k(k \oplus T))$.
-/

public section
open scoped TensorProduct

namespace Representation
/-! ### Monomial Degree Sets and Tuple-to-Monomial Permutation Fibers -/

/-- Degree-$j$ monomial exponent set $\mathcal{M}_j(\iota) = \{m \in \mathbb{N}^{(\iota)} \mid
\sum_{i \in \iota} m(i) = j\}$ on an index type $\iota$. -/
abbrev MonomialDeg (ι : Type*) (j : ℕ) : Type _ := { m : ι →₀ ℕ // (m.sum fun _ c ↦ c) = j }

/-- Definitional expansion of `Representation.MonomialDeg`. -/
theorem monomialDeg_def (ι : Type*) (j : ℕ) :
    MonomialDeg ι j = { m : ι →₀ ℕ // (m.sum fun _ c ↦ c) = j } := (rfl)

/-- Padded degree-$n$ monomial exponent set $\widetilde{\mathcal{M}}_n(\iota) = \{(a, m) \in
\mathbb{N} \times \mathbb{N}^{(\iota)} \mid a + \sum_{i \in \iota} m(i) = n\}$ on $k \oplus T$. -/
abbrev PaddedMonomialDeg (ι : Type*) (n : ℕ) : Type _ :=
  { p : ℕ × (ι →₀ ℕ) // p.1 + (p.2.sum fun _ c ↦ c) = n }

/-- Definitional expansion of `Representation.PaddedMonomialDeg`. -/
theorem paddedMonomialDeg_def (ι : Type*) (n : ℕ) :
    PaddedMonomialDeg ι n = { p : ℕ × (ι →₀ ℕ) // p.1 + (p.2.sum fun _ c ↦ c) = n } := (rfl)

/-- Degree-$j$ monomial exponent $\sum_{s < j} e_{u(s)} \in \mathcal{M}_j(\iota)$ associated with an
ordered tuple $u : \mathrm{Fin}\, j \to \iota$. -/
noncomputable def tupleToMonomialDeg {ι : Type*} {j : ℕ} (u : Fin j → ι) : MonomialDeg ι j :=
  ⟨∑ s : Fin j, Finsupp.single (u s) 1, (Finsupp.exists_sum_single_eq_iff _).mp ⟨u, rfl⟩⟩

/-- Coercion of `Representation.tupleToMonomialDeg` to `ι →₀ ℕ`. -/
@[simp, grind =] theorem tupleToMonomialDeg_val {ι : Type*} {j : ℕ} (u : Fin j → ι) :
    (tupleToMonomialDeg u).1 = ∑ s : Fin j, Finsupp.single (u s) 1 := (rfl)

/-- Precomposing $q : \mathrm{Fin}\, j \to \iota$ by $\sigma \in \mathfrak{S}_j$ preserves
`Representation.tupleToMonomialDeg`. -/
@[simp, grind =] theorem tupleToMonomialDeg_comp_perm {ι : Type*} {j : ℕ} (q : Fin j → ι)
    (σ : Equiv.Perm (Fin j)) : tupleToMonomialDeg (q ∘ σ) = tupleToMonomialDeg q :=
  Subtype.ext (Equiv.sum_comp σ fun s ↦ Finsupp.single (q s) 1)

/-- Two ordered $j$-tuples define the same degree-$j$ monomial in $\mathcal{M}_j(\iota)$ if and only
if they differ by a coordinate permutation in $\mathfrak{S}_j$. -/
theorem tupleToMonomialDeg_eq_iff_exists_perm {ι : Type*} {j : ℕ} {p q : Fin j → ι} :
    tupleToMonomialDeg p = tupleToMonomialDeg q ↔ ∃ σ : Equiv.Perm (Fin j), p = q ∘ σ := by
  rw [Subtype.ext_iff, tupleToMonomialDeg_val, tupleToMonomialDeg_val,
    Sym.sum_single_eq_sum_single_iff, eq_comm, Sym.ofFn_eq_ofFn_iff]
  simp only [eq_comm]

/-- Every degree-$j$ monomial $m \in \mathcal{M}_j(\iota)$ arises from some ordered tuple
$u : \mathrm{Fin}\, j \to \iota$. -/
theorem exists_tupleToMonomialDeg_eq {ι : Type*} {j : ℕ} (m : MonomialDeg ι j) :
    ∃ u : Fin j → ι, tupleToMonomialDeg u = m :=
  let ⟨u, hu⟩ := (Finsupp.exists_sum_single_eq_iff m.1).mpr m.2
  ⟨u, Subtype.ext hu⟩

/-! ### Padded Monomial Equivalences and Coordinate Veronese Splitting -/

/-- Equivalence $(\mathrm{Unit} \oplus \iota \to_0 \mathbb{N}) \simeq \mathbb{N} \times
(\iota \to_0 \mathbb{N})$ splitting off the scalar-summand coordinate `Sum.inl ()`. -/
noncomputable def sumUnitFinsuppEquiv (ι : Type*) : (Unit ⊕ ι →₀ ℕ) ≃ ℕ × (ι →₀ ℕ) :=
  (Finsupp.sumFinsuppEquivProdFinsupp (α := Unit) (β := ι) (γ := ℕ)).trans
    ((Finsupp.uniqueEquiv () (M := ℕ)).prodCongr (_root_.Equiv.refl (ι →₀ ℕ)))

theorem sumUnitFinsuppEquiv_def (ι : Type*) :
    sumUnitFinsuppEquiv ι = (Finsupp.sumFinsuppEquivProdFinsupp (α := Unit) (β := ι) (γ := ℕ)).trans
      ((Finsupp.uniqueEquiv () (M := ℕ)).prodCongr (_root_.Equiv.refl (ι →₀ ℕ))) := (rfl)

@[simp, grind =] theorem sumUnitFinsuppEquiv_apply (ι : Type*) (f : Unit ⊕ ι →₀ ℕ) :
    sumUnitFinsuppEquiv ι f = (f (Sum.inl ()), f.comapDomain Sum.inr Sum.inr_injective.injOn) := by
  simp [sumUnitFinsuppEquiv]

@[simp, grind =] theorem sumUnitFinsuppEquiv_symm_apply (ι : Type*) (p : ℕ × (ι →₀ ℕ)) :
    (sumUnitFinsuppEquiv ι).symm p = (Finsupp.single () p.1).sumElim p.2 := by
  simp [sumUnitFinsuppEquiv]

private theorem sum_sumUnitFinsuppEquiv (ι : Type*) (f : Unit ⊕ ι →₀ ℕ) :
    (sumUnitFinsuppEquiv ι f).1 + ((sumUnitFinsuppEquiv ι f).2.sum fun _ c ↦ c) =
      (f.sum fun _ c ↦ c) := by
  obtain ⟨⟨a, m⟩, rfl⟩ := (sumUnitFinsuppEquiv ι).symm.surjective f
  rw [_root_.Equiv.apply_symm_apply, sumUnitFinsuppEquiv_symm_apply, Finsupp.sum_sumElim,
    Finsupp.sum_single_index rfl]; rfl

private theorem sum_sumUnitFinsuppEquiv_symm (ι : Type*) {n : ℕ} (p : PaddedMonomialDeg ι n) :
    (((sumUnitFinsuppEquiv ι).symm p.1).sum fun _ c ↦ c) = n := by
  rw [← sum_sumUnitFinsuppEquiv ι ((sumUnitFinsuppEquiv ι).symm p.1),
    (sumUnitFinsuppEquiv ι).apply_symm_apply]; exact p.2

/-- Canonical bijection $\mathcal{M}_n(\mathrm{Unit} \oplus \iota) \simeq
\widetilde{\mathcal{M}}_n(\iota)$ identifying degree-$n$ monomials on $k \oplus T$ with padded
degree-$n$ exponent pairs. -/
noncomputable def sumUnitMonomialDegEquiv (ι : Type*) (n : ℕ) :
    MonomialDeg (Unit ⊕ ι) n ≃ PaddedMonomialDeg ι n where
  toFun m := ⟨sumUnitFinsuppEquiv ι m.1, (sum_sumUnitFinsuppEquiv ι m.1).trans m.2⟩
  invFun p := ⟨(sumUnitFinsuppEquiv ι).symm p.1, sum_sumUnitFinsuppEquiv_symm ι p⟩
  left_inv m := Subtype.ext ((sumUnitFinsuppEquiv ι).symm_apply_apply m.1)
  right_inv p := Subtype.ext ((sumUnitFinsuppEquiv ι).apply_symm_apply p.1)

@[simp, grind =] theorem sumUnitMonomialDegEquiv_apply_val (ι : Type*) (n : ℕ)
    (m : MonomialDeg (Unit ⊕ ι) n) :
    (sumUnitMonomialDegEquiv ι n m).1 = sumUnitFinsuppEquiv ι m.1 := (rfl)

@[simp, grind =] theorem sumUnitMonomialDegEquiv_symm_apply_val (ι : Type*) (n : ℕ)
    (p : PaddedMonomialDeg ι n) :
    ((sumUnitMonomialDegEquiv ι n).symm p).1 = (sumUnitFinsuppEquiv ι).symm p.1 := (rfl)

private theorem paddedMonomialDeg_snd_sum_lt {ι : Type*} {n : ℕ} (p : PaddedMonomialDeg ι n) :
    (p.1.2.sum fun _ c ↦ c) < n + 1 := by have hp := p.2; omega

private theorem paddedMonomialDeg_inv_deg_eq {ι : Type*} {n : ℕ}
    (s : Σ j : Fin (n + 1), MonomialDeg ι j.1) :
    (n - s.1.1) + (s.2.1.sum fun _ c ↦ c) = n := by have hj := s.1.2; have hm := s.2.2; omega

private theorem paddedMonomialDeg_left_inv {ι : Type*} {n : ℕ} (p : PaddedMonomialDeg ι n) :
    (⟨(n - (p.1.2.sum fun _ c ↦ c), p.1.2), paddedMonomialDeg_inv_deg_eq
      ⟨⟨p.1.2.sum fun _ c ↦ c, paddedMonomialDeg_snd_sum_lt p⟩, ⟨p.1.2, rfl⟩⟩⟩ :
      PaddedMonomialDeg ι n) = p := by
  rcases p with ⟨⟨a, m⟩, h⟩; dsimp only at h ⊢; refine Subtype.ext (Prod.ext ?_ rfl)
  dsimp only; omega

private theorem paddedMonomialDeg_right_inv {ι : Type*} {n : ℕ}
    (s : Σ j : Fin (n + 1), MonomialDeg ι j.1) :
    (⟨⟨s.2.1.sum fun _ c ↦ c,
        paddedMonomialDeg_snd_sum_lt ⟨(n - s.1.1, s.2.1), paddedMonomialDeg_inv_deg_eq s⟩⟩,
      ⟨s.2.1, rfl⟩⟩ : Σ j : Fin (n + 1), MonomialDeg ι j.1) = s := by
  rcases s with ⟨⟨j, hj⟩, ⟨m, hm⟩⟩; dsimp only at hm ⊢; subst hm; rfl

/-- Canonical bijection $\widetilde{\mathcal{M}}_n(\iota) \simeq \bigsqcup_{j = 0}^n
\mathcal{M}_j(\iota)$ sending $(a, m) \mapsto (\sum_i m(i), m)$ with inverse $(j, m) \mapsto
(n - j, m)$. -/
def paddedMonomialDegEquiv (ι : Type*) (n : ℕ) :
    PaddedMonomialDeg ι n ≃ Σ j : Fin (n + 1), MonomialDeg ι j.1 where
  toFun p := ⟨⟨p.1.2.sum fun _ c ↦ c, paddedMonomialDeg_snd_sum_lt p⟩, ⟨p.1.2, rfl⟩⟩
  invFun s := ⟨(n - s.1.1, s.2.1), paddedMonomialDeg_inv_deg_eq s⟩
  left_inv := paddedMonomialDeg_left_inv
  right_inv := paddedMonomialDeg_right_inv

theorem paddedMonomialDegEquiv_def (ι : Type*) (n : ℕ) (p : PaddedMonomialDeg ι n) :
    (paddedMonomialDegEquiv ι n p).1.1 = (p.1.2.sum fun _ c ↦ c) ∧
      (paddedMonomialDegEquiv ι n p).2.1 = p.1.2 := ⟨rfl, rfl⟩

@[simp, grind =] theorem paddedMonomialDegEquiv_apply_fst_val {ι : Type*} {n : ℕ}
    (p : PaddedMonomialDeg ι n) :
    (paddedMonomialDegEquiv ι n p).1.1 = p.1.2.sum fun _ c ↦ c := (rfl)

@[simp, grind =] theorem paddedMonomialDegEquiv_apply_snd_val {ι : Type*} {n : ℕ}
    (p : PaddedMonomialDeg ι n) : (paddedMonomialDegEquiv ι n p).2.1 = p.1.2 := (rfl)

@[simp, grind =] theorem paddedMonomialDegEquiv_symm_apply_val {ι : Type*} {n : ℕ}
    (s : Σ j : Fin (n + 1), MonomialDeg ι j.1) :
    ((paddedMonomialDegEquiv ι n).symm s).1 = (n - s.1.1, s.2.1) := (rfl)

section VeroneseFinsupp
variable (k ι : Type*) [Semiring k] (n : ℕ)

/-- Coordinate Veronese direct-sum decomposition $k^{(\widetilde{\mathcal{M}}_n(\iota))} \simeq_k
\bigoplus_{j = 0}^n k^{(\mathcal{M}_j(\iota))}$ over any semiring $k$. -/
noncomputable def veroneseFinsuppEquiv :
    (PaddedMonomialDeg ι n →₀ k) ≃ₗ[k] Π₀ j : Fin (n + 1), (MonomialDeg ι j.1 →₀ k) :=
  (Finsupp.domLCongr (paddedMonomialDegEquiv ι n)).trans (sigmaFinsuppLequivDFinsupp (R := k))

theorem veroneseFinsuppEquiv_def :
    veroneseFinsuppEquiv k ι n = (Finsupp.domLCongr (paddedMonomialDegEquiv ι n)).trans
      (sigmaFinsuppLequivDFinsupp (R := k)) := (rfl)

@[simp, grind =] theorem veroneseFinsuppEquiv_apply (f : PaddedMonomialDeg ι n →₀ k)
    (j : Fin (n + 1)) (m : MonomialDeg ι j.1) :
    veroneseFinsuppEquiv k ι n f j m = f ((paddedMonomialDegEquiv ι n).symm ⟨j, m⟩) := (rfl)

@[simp, grind =] theorem veroneseFinsuppEquiv_symm_apply
    (g : Π₀ j : Fin (n + 1), (MonomialDeg ι j.1 →₀ k)) (p : PaddedMonomialDeg ι n) :
    (veroneseFinsuppEquiv k ι n).symm g p =
      g (paddedMonomialDegEquiv ι n p).1 (paddedMonomialDegEquiv ι n p).2 := (rfl)

@[simp, grind =] theorem veroneseFinsuppEquiv_single (p : PaddedMonomialDeg ι n) (c : k) :
    veroneseFinsuppEquiv k ι n (Finsupp.single p c) = DFinsupp.single
      (paddedMonomialDegEquiv ι n p).1 (Finsupp.single (paddedMonomialDegEquiv ι n p).2 c) := by
  rw [veroneseFinsuppEquiv_def, LinearEquiv.trans_apply, Finsupp.domLCongr_single]
  exact sigmaFinsuppEquivDFinsupp_single (paddedMonomialDegEquiv ι n p) c

@[simp, grind =] theorem veroneseFinsuppEquiv_symm_single (j : Fin (n + 1))
    (m : MonomialDeg ι j.1) (c : k) :
    (veroneseFinsuppEquiv k ι n).symm (DFinsupp.single j (Finsupp.single m c)) =
      Finsupp.single ((paddedMonomialDegEquiv ι n).symm ⟨j, m⟩) c := by
  apply (veroneseFinsuppEquiv k ι n).injective
  rw [LinearEquiv.apply_symm_apply, veroneseFinsuppEquiv_single,
    (paddedMonomialDegEquiv ι n).apply_symm_apply]

end VeroneseFinsupp

/-! ### Monomial Basis Isomorphism and Module-Level Veronese Decomposition -/

namespace CoinvariantSymPower
section CommRing
variable {k ι T : Type*} [CommRing k] [AddCommGroup T] [Module k T]

private noncomputable def tensorToMonomialFinsupp (b : Module.Basis ι k T) (j : ℕ) :
    (⨂[k]^j T) →ₗ[k] (MonomialDeg ι j →₀ k) :=
  (Basis.piTensorProduct (fun _ : Fin j ↦ b)).constr k
    (fun u ↦ Finsupp.single (tupleToMonomialDeg u) 1)

private theorem tensorToMonomialFinsupp_tprod (b : Module.Basis ι k T) (j : ℕ) (u : Fin j → ι) :
    tensorToMonomialFinsupp b j (⨂ₜ[k] s, b (u s)) = Finsupp.single (tupleToMonomialDeg u) 1 := by
  rw [← Basis.piTensorProduct_apply (fun _ : Fin j ↦ b) u]
  exact Module.Basis.constr_basis _ _ _ _

private theorem tensorToMonomialFinsupp_comp_reindex (b : Module.Basis ι k T) (j : ℕ)
    (σ : Equiv.Perm (Fin j)) :
    tensorToMonomialFinsupp b j ∘ₗ
        (PiTensorProduct.reindex k (fun _ : Fin j ↦ T) σ).toLinearMap =
      tensorToMonomialFinsupp b j := by
  refine PiTensorProduct.ext (Module.Basis.ext_multilinear (fun _ : Fin j ↦ b) fun u ↦ ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.reindex_tprod]
  change tensorToMonomialFinsupp b j (⨂ₜ[k] s, b ((u ∘ σ.symm) s)) = _
  rw [tensorToMonomialFinsupp_tprod, tensorToMonomialFinsupp_tprod, tupleToMonomialDeg_comp_perm]

private noncomputable def toMonomialFinsupp (b : Module.Basis ι k T) (j : ℕ) :
    CoinvariantSymPower k (Fin j) T →ₗ[k] (MonomialDeg ι j →₀ k) :=
  lift (tensorToMonomialFinsupp b j) (tensorToMonomialFinsupp_comp_reindex b j)

private theorem toMonomialFinsupp_mk_tprod (b : Module.Basis ι k T) (j : ℕ) (u : Fin j → ι) :
    toMonomialFinsupp b j (mk (⨂ₜ[k] s, b (u s))) = Finsupp.single (tupleToMonomialDeg u) 1 := by
  rw [toMonomialFinsupp, lift_mk, tensorToMonomialFinsupp_tprod]

/-- Coinvariant symmetric basis monomial in $S^j_k(T)$ attached to a degree-$j$ exponent vector
$m \in \mathcal{M}_j(\iota)$ relative to a basis $b$ of $T$. -/
noncomputable def monomialBasisElem (b : Module.Basis ι k T) (j : ℕ) (m : MonomialDeg ι j) :
    CoinvariantSymPower k (Fin j) T :=
  mk (⨂ₜ[k] s, b (Classical.choose (exists_tupleToMonomialDeg_eq m) s))

theorem monomialBasisElem_def (b : Module.Basis ι k T) (j : ℕ) (m : MonomialDeg ι j) :
    monomialBasisElem b j m =
      mk (⨂ₜ[k] s, b (Classical.choose (exists_tupleToMonomialDeg_eq m) s)) := (rfl)

@[simp, grind =] theorem monomialBasisElem_tuple (b : Module.Basis ι k T) (j : ℕ) (u : Fin j → ι) :
    monomialBasisElem b j (tupleToMonomialDeg u) = mk (⨂ₜ[k] s, b (u s)) := by
  rw [monomialBasisElem_def]
  obtain ⟨σ, hσ⟩ := tupleToMonomialDeg_eq_iff_exists_perm.mp
    (Classical.choose_spec (exists_tupleToMonomialDeg_eq (tupleToMonomialDeg u)))
  have hrew : (fun s ↦ b (Classical.choose (exists_tupleToMonomialDeg_eq (tupleToMonomialDeg u)) s))
      = fun s ↦ b (u (σ s)) := funext fun s ↦ congrArg b (congr_fun hσ s)
  rw [hrew]; exact mk_tprod_equiv σ (fun s ↦ b (u s))

private noncomputable def ofMonomialFinsupp (b : Module.Basis ι k T) (j : ℕ) :
    (MonomialDeg ι j →₀ k) →ₗ[k] CoinvariantSymPower k (Fin j) T :=
  Finsupp.linearCombination k (monomialBasisElem b j)

private theorem ofMonomialFinsupp_left_inv (b : Module.Basis ι k T) (j : ℕ) :
    ofMonomialFinsupp b j ∘ₗ toMonomialFinsupp b j = LinearMap.id := by
  refine hom_ext (PiTensorProduct.ext (Module.Basis.ext_multilinear (fun _ : Fin j ↦ b) fun u ↦ ?_))
  simp [toMonomialFinsupp_mk_tprod, ofMonomialFinsupp]

private theorem ofMonomialFinsupp_right_inv (b : Module.Basis ι k T) (j : ℕ) :
    toMonomialFinsupp b j ∘ₗ ofMonomialFinsupp b j = LinearMap.id := by
  refine Finsupp.lhom_ext' fun m ↦ LinearMap.ext fun c ↦ ?_
  obtain ⟨u, rfl⟩ := exists_tupleToMonomialDeg_eq m
  simp [ofMonomialFinsupp, toMonomialFinsupp_mk_tprod]

/-- Canonical universe-polymorphic $k$-linear monomial basis isomorphism
$S^j_k(T) \simeq_k k^{(\mathcal{M}_j(\iota))}$ for a free $k$-module $T$ with basis $b$. -/
noncomputable def monomialEquiv (b : Module.Basis ι k T) (j : ℕ) :
    CoinvariantSymPower k (Fin j) T ≃ₗ[k] (MonomialDeg ι j →₀ k) :=
  LinearEquiv.ofLinearMap (toMonomialFinsupp b j) (ofMonomialFinsupp b j)
    (ofMonomialFinsupp_right_inv b j) (ofMonomialFinsupp_left_inv b j)

theorem monomialEquiv_def (b : Module.Basis ι k T) (j : ℕ) (m : MonomialDeg ι j) :
    (monomialEquiv b j).symm (Finsupp.single m 1) = monomialBasisElem b j m := by
  simp [monomialEquiv, ofMonomialFinsupp]

@[simp, grind ←] theorem monomialEquiv_mk_tprod (b : Module.Basis ι k T) (j : ℕ) (u : Fin j → ι) :
    monomialEquiv b j (mk (⨂ₜ[k] s, b (u s))) = Finsupp.single (tupleToMonomialDeg u) 1 :=
  toMonomialFinsupp_mk_tprod b j u

@[simp, grind =] theorem monomialEquiv_symm_single_tuple (b : Module.Basis ι k T) (j : ℕ)
    (u : Fin j → ι) (c : k) :
    (monomialEquiv b j).symm (Finsupp.single (tupleToMonomialDeg u) c) =
      c • mk (⨂ₜ[k] s, b (u s)) := by simp [monomialEquiv, ofMonomialFinsupp]

/-- Induced monomial $k$-basis of $S^j_k(T)$ indexed by `Representation.MonomialDeg ι j`. -/
noncomputable def monomialBasis (b : Module.Basis ι k T) (j : ℕ) :
    Module.Basis (MonomialDeg ι j) k (CoinvariantSymPower k (Fin j) T) :=
  Module.Basis.ofRepr (monomialEquiv b j)

theorem monomialBasis_def (b : Module.Basis ι k T) (j : ℕ) :
    monomialBasis b j = Module.Basis.ofRepr (monomialEquiv b j) := (rfl)

@[simp, grind =] theorem monomialBasis_repr (b : Module.Basis ι k T) (j : ℕ) :
    (monomialBasis b j).repr = monomialEquiv b j := (rfl)

@[simp, grind =] theorem monomialBasis_apply (b : Module.Basis ι k T) (j : ℕ)
    (m : MonomialDeg ι j) : monomialBasis b j m = monomialBasisElem b j m := by
  rw [monomialBasis_def, Module.Basis.coe_ofRepr]; exact monomialEquiv_def b j m

/-- Module-level Veronese direct-sum decomposition
$S^n_k(k \oplus T) \simeq_k \bigoplus_{j = 0}^n S^j_k(T)$ on coinvariant symmetric powers for any
free $k$-module $T$ with basis $b$ indexed by $\iota$. -/
noncomputable def veroneseEquiv (b : Module.Basis ι k T) (n : ℕ) :
    CoinvariantSymPower k (Fin n) (k × T) ≃ₗ[k]
      Π₀ j : Fin (n + 1), CoinvariantSymPower k (Fin j.1) T :=
  ((monomialEquiv ((Module.Basis.singleton Unit k).prod b) n).trans
    (Finsupp.domLCongr (sumUnitMonomialDegEquiv ι n))).trans ((veroneseFinsuppEquiv k ι n).trans
      (DFinsupp.mapRange.linearEquiv fun j : Fin (n + 1) ↦ (monomialEquiv b j.1).symm))

theorem veroneseEquiv_def (b : Module.Basis ι k T) (n : ℕ) :
    veroneseEquiv b n = ((monomialEquiv ((Module.Basis.singleton Unit k).prod b) n).trans
      (Finsupp.domLCongr (sumUnitMonomialDegEquiv ι n))).trans ((veroneseFinsuppEquiv k ι n).trans
      (DFinsupp.mapRange.linearEquiv fun j : Fin (n + 1) ↦ (monomialEquiv b j.1).symm)) := (rfl)

@[simp, grind =] theorem veroneseEquiv_apply (b : Module.Basis ι k T) (n : ℕ)
    (x : CoinvariantSymPower k (Fin n) (k × T)) (j : Fin (n + 1)) :
    veroneseEquiv b n x j = (monomialEquiv b j.1).symm (veroneseFinsuppEquiv k ι n
      (Finsupp.domLCongr (R := k) (M := k) (sumUnitMonomialDegEquiv ι n)
        (monomialEquiv ((Module.Basis.singleton Unit k).prod b) n x)) j) := by simp [veroneseEquiv]

@[simp, grind =] theorem veroneseEquiv_symm_apply (b : Module.Basis ι k T) (n : ℕ)
    (g : Π₀ j : Fin (n + 1), CoinvariantSymPower k (Fin j.1) T) :
    (veroneseEquiv b n).symm g =
      (monomialEquiv ((Module.Basis.singleton Unit k).prod b) n).symm
        ((Finsupp.domLCongr (R := k) (M := k) (sumUnitMonomialDegEquiv ι n)).symm
          ((veroneseFinsuppEquiv k ι n).symm
            (DFinsupp.mapRange.linearEquiv (fun j : Fin (n + 1) ↦ monomialEquiv b j.1) g))) := (rfl)

private theorem mapRange_monomialEquiv_symm_single (b : Module.Basis ι k T) (n : ℕ)
    (j : Fin (n + 1)) (f : MonomialDeg ι j.1 →₀ k) :
    DFinsupp.mapRange.linearEquiv (fun i : Fin (n + 1) ↦ (monomialEquiv b i.1).symm)
      (DFinsupp.single j f) = DFinsupp.single j ((monomialEquiv b j.1).symm f) := by
  classical ext i; rw [DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_single]

@[simp] theorem veroneseEquiv_mk_tprod_inr (b : Module.Basis ι k T) (n : ℕ) (u : Fin n → ι) :
    veroneseEquiv b n (mk (⨂ₜ[k] s, ((0 : k), b (u s)))) =
      DFinsupp.single (Fin.last n) (mk (⨂ₜ[k] s, b (u s))) := by
  have hbasis : (fun s : Fin n ↦ ((0 : k), b (u s))) =
      fun s ↦ ((Module.Basis.singleton Unit k).prod b) (Sum.inr (u s)) :=
    funext fun _ ↦ by simp [Module.Basis.prod_apply]
  have hsum : sumUnitMonomialDegEquiv ι n (tupleToMonomialDeg (fun s ↦ Sum.inr (u s))) =
      (paddedMonomialDegEquiv ι n).symm ⟨Fin.last n, tupleToMonomialDeg u⟩ :=
    Subtype.ext <| Prod.ext (by simp) (by ext i; classical simp [Finsupp.single_apply])
  have hlast : (fun s : Fin (Fin.last n).1 ↦ b (u s)) = fun s : Fin n ↦ b (u s) := (rfl)
  rw [hbasis, veroneseEquiv_def, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, monomialEquiv_mk_tprod, Finsupp.domLCongr_single, hsum,
    veroneseFinsuppEquiv_single, _root_.Equiv.apply_symm_apply, mapRange_monomialEquiv_symm_single]
  dsimp only; rw [monomialEquiv_symm_single_tuple, one_smul]
  exact congrArg (DFinsupp.single (Fin.last n))
    (congrArg mk (congrArg (PiTensorProduct.tprod k) hlast))

@[simp, grind =] theorem veroneseEquiv_mk_tprod_inl (b : Module.Basis ι k T) (n : ℕ) :
    veroneseEquiv b n (mk (⨂ₜ[k] (_ : Fin n), ((1 : k), (0 : T)))) =
      DFinsupp.single (0 : Fin (n + 1)) (mk (⨂ₜ[k] (_ : Fin 0), (0 : T))) := by
  have hbasis : (fun _ : Fin n ↦ ((1 : k), (0 : T))) =
      fun _ ↦ ((Module.Basis.singleton Unit k).prod b) (Sum.inl ()) :=
    funext fun _ ↦ by simp [Module.Basis.prod_apply]
  have hsum :
      sumUnitMonomialDegEquiv ι n (tupleToMonomialDeg (fun _ : Fin n ↦ (Sum.inl () : Unit ⊕ ι))) =
      (paddedMonomialDegEquiv ι n).symm
        ⟨(0 : Fin (n + 1)), tupleToMonomialDeg (fun s : Fin (0 : Fin (n + 1)).1 ↦ s.elim0)⟩ :=
    Subtype.ext <| Prod.ext (by simp) (by ext i; simp)
  have hfin0 : (fun s : Fin 0 ↦ b s.elim0) = fun _ : Fin 0 ↦ (0 : T) := funext fun s ↦ s.elim0
  rw [hbasis, veroneseEquiv_def, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, monomialEquiv_mk_tprod, Finsupp.domLCongr_single, hsum,
    veroneseFinsuppEquiv_single, _root_.Equiv.apply_symm_apply, mapRange_monomialEquiv_symm_single]
  dsimp only; rw [monomialEquiv_symm_single_tuple, one_smul]
  exact congrArg (DFinsupp.single (0 : Fin (n + 1)))
    (congrArg mk (congrArg (PiTensorProduct.tprod k) hfin0))

/-- Inverse evaluation of `Representation.CoinvariantSymPower.veroneseEquiv` on a single degree-$j$
basis tensor in $S^j_k(T)$. -/
theorem veroneseEquiv_symm_single_mk_tprod (b : Module.Basis ι k T) (n : ℕ)
    (j : Fin (n + 1)) (u : Fin j.1 → ι) :
    (veroneseEquiv b n).symm (DFinsupp.single j (mk (⨂ₜ[k] s, b (u s)))) =
      monomialBasisElem ((Module.Basis.singleton Unit k).prod b) n
        ((sumUnitMonomialDegEquiv ι n).symm
          ((paddedMonomialDegEquiv ι n).symm ⟨j, tupleToMonomialDeg u⟩)) := by
  rw [veroneseEquiv_symm_apply]
  have hmap : DFinsupp.mapRange.linearEquiv (fun i : Fin (n + 1) ↦ monomialEquiv b i.1)
      (DFinsupp.single j (mk (⨂ₜ[k] s, b (u s)))) =
      DFinsupp.single j (Finsupp.single (tupleToMonomialDeg u) 1) := by
    classical ext i
    rw [DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_single, monomialEquiv_mk_tprod]
  rw [hmap, veroneseFinsuppEquiv_symm_single, Finsupp.domLCongr_symm, Finsupp.domLCongr_single,
    monomialEquiv_def]

end CommRing
end CoinvariantSymPower

/-! ### Hockey-Stick Binomial Identities for Veronese Dimensions -/

/-- Hockey-stick identity $\sum_{j = 0}^n \binom{j + r}{j} = \binom{n + r + 1}{n}$. -/
theorem sum_range_choose_add_self (n r : ℕ) :
    (∑ j ∈ Finset.range (n + 1), (j + r).choose j) = (n + r + 1).choose n := by
  rw [Finset.sum_congr rfl fun _ _ ↦ Nat.choose_symm_add, Nat.sum_range_add_choose,
    Nat.add_assoc n r 1, Nat.choose_symm_add, ← Nat.add_assoc]

/-- Veronese dimension identity $\sum_{j = 0}^n \binom{j + r - 1}{j} = \binom{n + r}{n}$ for
$r \ge 1$, matching the rank decomposition of $S^n_k(k \oplus T) \simeq_k \bigoplus_{j = 0}^n
S^j_k(T)$ when $\mathrm{rk}_k(T) = r$. -/
theorem sum_choose_veronese_dim (n r : ℕ) (hr : 1 ≤ r) :
    (∑ j ∈ Finset.range (n + 1), (j + (r - 1)).choose j) = (n + r).choose n := by
  rw [sum_range_choose_add_self n (r - 1), Nat.add_assoc, Nat.sub_add_cancel hr]

end Representation

namespace YoungDiagram
/-! ### Plethysm Weight-Space and Highest-Weight Module Embeddings -/

private theorem tMonomialToPaddedMonomial_deg_eq {μ : YoungDiagram} {n : ℕ}
    (m : μ.TMonomial) (hm : μ.tDegree m ≤ n) :
    (n - μ.tDegree m) + ((Finsupp.equivFunOnFinite.symm m).sum fun _ c ↦ c) = n := by
  have hsum : ((Finsupp.equivFunOnFinite.symm m).sum fun _ c ↦ c) = μ.tDegree m := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), tDegree_apply]; rfl
  rw [hsum]; omega

/-- Padded degree-$n$ exponent pair $(n - \deg_T(m), m) \in
\widetilde{\mathcal{M}}_n(\{0, \dots, \ell(\mu) - 1\})$ associated with $m \in \mathcal{T}(\mu)$
satisfying $\deg_T(m) \le n$. -/
noncomputable def tMonomialToPaddedMonomial {μ : YoungDiagram} {n : ℕ}
    (m : μ.TMonomial) (hm : μ.tDegree m ≤ n) :
    Representation.PaddedMonomialDeg (Fin (μ.colLen 0)) n :=
  ⟨(n - μ.tDegree m, Finsupp.equivFunOnFinite.symm m), tMonomialToPaddedMonomial_deg_eq m hm⟩

@[simp, grind =] theorem tMonomialToPaddedMonomial_val {μ : YoungDiagram} {n : ℕ}
    (m : μ.TMonomial) (hm : μ.tDegree m ≤ n) :
    (tMonomialToPaddedMonomial m hm).1 = (n - μ.tDegree m, Finsupp.equivFunOnFinite.symm m) := (rfl)

private theorem plethysmConfig_toFinsupp_pmap_sum_eq {μ : YoungDiagram} {d n : ℕ}
    (x : μ.PlethysmConfig d n) :
    ((Multiset.toFinsupp (x.1.pmap (fun m hm ↦ tMonomialToPaddedMonomial m hm)
      (isPlethysmConfig_iff.mp x.2).2.2)).sum fun _ c ↦ c) = d := by
  let s := x.1.pmap (fun m hm ↦ tMonomialToPaddedMonomial m hm) (isPlethysmConfig_iff.mp x.2).2.2
  have hcard := Finsupp.card_toMultiset (Multiset.toFinsupp s)
  rw [Multiset.toFinsupp_toMultiset] at hcard
  exact hcard.symm.trans ((Multiset.card_pmap _ _ _).trans (isPlethysmConfig_iff.mp x.2).1)

/-- Degree-$d$ outer monomial in $\mathcal{M}_d\bigl(\widetilde{\mathcal{M}}_n(\{0, \dots,
\ell(\mu) - 1\})\bigr)$ associated with a plethysm configuration $x \in \mathcal{C}(\mu, d, n)$. -/
noncomputable def plethysmConfigToMonomialDeg {μ : YoungDiagram} {d n : ℕ}
    (x : μ.PlethysmConfig d n) :
    Representation.MonomialDeg (Representation.PaddedMonomialDeg (Fin (μ.colLen 0)) n) d :=
  ⟨Multiset.toFinsupp
      (x.1.pmap (fun m hm ↦ tMonomialToPaddedMonomial m hm) (isPlethysmConfig_iff.mp x.2).2.2),
    plethysmConfig_toFinsupp_pmap_sum_eq x⟩

@[simp, grind =] theorem plethysmConfigToMonomialDeg_val {μ : YoungDiagram} {d n : ℕ}
    (x : μ.PlethysmConfig d n) : (plethysmConfigToMonomialDeg x).1 = Multiset.toFinsupp (x.1.pmap
      (fun m hm ↦ tMonomialToPaddedMonomial m hm) (isPlethysmConfig_iff.mp x.2).2.2) := (rfl)

/-- `YoungDiagram.plethysmConfigToMonomialDeg` embeds $\mathcal{C}(\mu, d, n)$ injectively into
$\mathcal{M}_d\bigl(\widetilde{\mathcal{M}}_n(\{0, \dots, \ell(\mu) - 1\})\bigr)$. -/
theorem plethysmConfigToMonomialDeg_injective (μ : YoungDiagram) (d n : ℕ) :
    Function.Injective (plethysmConfigToMonomialDeg (μ := μ) (d := d) (n := n)) := by
  intro x₁ x₂ h
  have hrec := congrArg
    (Multiset.map fun p : Representation.PaddedMonomialDeg (Fin (μ.colLen 0)) n ↦
      (Finsupp.equivFunOnFinite p.1.2 : μ.TMonomial))
    (Multiset.toFinsupp.injective (congrArg Subtype.val h))
  simp only [Multiset.map_pmap, tMonomialToPaddedMonomial_val, Equiv.apply_symm_apply,
    Multiset.pmap_eq_map, Multiset.map_id'] at hrec
  exact Subtype.ext hrec

section PlethysmModule
variable {k T : Type*} [CommRing k] [AddCommGroup T] [Module k T]
  (μ : YoungDiagram) (b : Module.Basis (Fin (μ.colLen 0)) k T)

/-- Induced $k$-basis of $S^n_k(k \oplus T)$ indexed by
$\widetilde{\mathcal{M}}_n(\{0, \dots, \ell(\mu) - 1\})$ from a row-indexed basis $b$ of $T$. -/
noncomputable def coinvariantSymPowerProdBasis (n : ℕ) :
    Module.Basis (Representation.PaddedMonomialDeg (Fin (μ.colLen 0)) n) k
      (Representation.CoinvariantSymPower k (Fin n) (k × T)) :=
  Module.Basis.ofRepr
    ((Representation.CoinvariantSymPower.monomialEquiv ((Module.Basis.singleton Unit k).prod b)
        n).trans (Finsupp.domLCongr (Representation.sumUnitMonomialDegEquiv (Fin (μ.colLen 0)) n)))

theorem coinvariantSymPowerProdBasis_def (n : ℕ) :
    μ.coinvariantSymPowerProdBasis b n = Module.Basis.ofRepr
      ((Representation.CoinvariantSymPower.monomialEquiv ((Module.Basis.singleton Unit k).prod b)
          n).trans
        (Finsupp.domLCongr (Representation.sumUnitMonomialDegEquiv (Fin (μ.colLen 0)) n))) := (rfl)

@[simp, grind =] theorem coinvariantSymPowerProdBasis_repr (n : ℕ) :
    (μ.coinvariantSymPowerProdBasis b n).repr =
      (Representation.CoinvariantSymPower.monomialEquiv ((Module.Basis.singleton Unit k).prod b)
          n).trans
        (Finsupp.domLCongr (Representation.sumUnitMonomialDegEquiv (Fin (μ.colLen 0)) n)) := (rfl)

/-- Canonical $k$-linear plethysm weight-space embedding
$\Psi_{k, \mu, d, n} : W_k(\mu, d, n) \to S^d_k(S^n_k(k \oplus T))$. -/
noncomputable def weightSpaceToPlethysm (d n : ℕ) :
    μ.PlethysmWeightSpace k d n →ₗ[k]
      Representation.CoinvariantSymPower k (Fin d)
        (Representation.CoinvariantSymPower k (Fin n) (k × T)) :=
  (Representation.CoinvariantSymPower.monomialEquiv
      (μ.coinvariantSymPowerProdBasis b n) d).symm.toLinearMap.comp
    (Finsupp.lmapDomain k k (plethysmConfigToMonomialDeg (μ := μ) (d := d) (n := n)))

theorem weightSpaceToPlethysm_def (d n : ℕ) :
    μ.weightSpaceToPlethysm b d n =
      (Representation.CoinvariantSymPower.monomialEquiv
          (μ.coinvariantSymPowerProdBasis b n) d).symm.toLinearMap.comp
        (Finsupp.lmapDomain k k (plethysmConfigToMonomialDeg (μ := μ) (d := d) (n := n))) := (rfl)

@[simp, grind =] theorem weightSpaceToPlethysm_single (d n : ℕ) (x : μ.PlethysmConfig d n)
    (c : k) : μ.weightSpaceToPlethysm b d n (Finsupp.single x c) =
      (Representation.CoinvariantSymPower.monomialEquiv (μ.coinvariantSymPowerProdBasis b n) d).symm
        (Finsupp.single (plethysmConfigToMonomialDeg x) c) := by simp [weightSpaceToPlethysm]

/-- The $k$-linear plethysm weight-space map `YoungDiagram.weightSpaceToPlethysm` is injective. -/
theorem weightSpaceToPlethysm_injective (d n : ℕ) :
    Function.Injective (μ.weightSpaceToPlethysm b d n) :=
  (Representation.CoinvariantSymPower.monomialEquiv
      (μ.coinvariantSymPowerProdBasis b n) d).symm.injective.comp
    (Finsupp.mapDomain_injective (plethysmConfigToMonomialDeg_injective μ d n))

/-- Restriction of `YoungDiagram.weightSpaceToPlethysm` to the combinatorial highest-weight
submodule $\mathrm{HW}_k(\mu, d, n) \to S^d_k(S^n_k(k \oplus T))$. -/
noncomputable def hwToPlethysm (d n : ℕ) :
    μ.PlethysmHW k d n →ₗ[k]
      Representation.CoinvariantSymPower k (Fin d)
        (Representation.CoinvariantSymPower k (Fin n) (k × T)) :=
  (μ.weightSpaceToPlethysm b d n).comp (μ.PlethysmHW k d n).subtype

theorem hwToPlethysm_def (d n : ℕ) :
    μ.hwToPlethysm b d n = (μ.weightSpaceToPlethysm b d n).comp (μ.PlethysmHW k d n).subtype :=
  (rfl)

@[simp, grind =] theorem hwToPlethysm_apply (d n : ℕ) (v : μ.PlethysmHW k d n) :
    μ.hwToPlethysm b d n v = μ.weightSpaceToPlethysm b d n v.1 := (rfl)

/-- The restricted highest-weight embedding `YoungDiagram.hwToPlethysm` into
$S^d_k(S^n_k(k \oplus T))$ is injective. -/
theorem hwToPlethysm_injective (d n : ℕ) : Function.Injective (μ.hwToPlethysm b d n) :=
  (μ.weightSpaceToPlethysm_injective b d n).comp Subtype.val_injective

/-- Canonical $k$-linear isomorphism from $\mathrm{HW}_k(\mu, d, n)$ onto its image submodule inside
$S^d_k(S^n_k(k \oplus T))$. -/
noncomputable def plethysmHWEquivRange (d n : ℕ) :
    μ.PlethysmHW k d n ≃ₗ[k] LinearMap.range (μ.hwToPlethysm b d n) :=
  LinearEquiv.ofInjective (μ.hwToPlethysm b d n) (μ.hwToPlethysm_injective b d n)

theorem plethysmHWEquivRange_def (d n : ℕ) :
    μ.plethysmHWEquivRange b d n =
      LinearEquiv.ofInjective (μ.hwToPlethysm b d n) (μ.hwToPlethysm_injective b d n) := (rfl)

@[simp, grind =] theorem plethysmHWEquivRange_apply_coe (d n : ℕ) (v : μ.PlethysmHW k d n) :
    (μ.plethysmHWEquivRange b d n v :
      Representation.CoinvariantSymPower k (Fin d)
        (Representation.CoinvariantSymPower k (Fin n) (k × T))) =
      μ.hwToPlethysm b d n v := (rfl)

@[simp, grind =] theorem plethysmHWEquivRange_symm_apply (d n : ℕ) (v : μ.PlethysmHW k d n)
    (h : μ.weightSpaceToPlethysm b d n v.1 ∈ LinearMap.range (μ.hwToPlethysm b d n)) :
    (μ.plethysmHWEquivRange b d n).symm ⟨μ.weightSpaceToPlethysm b d n v.1, h⟩ = v := by
  apply (μ.plethysmHWEquivRange b d n).injective; ext; simp

@[simp, grind =] theorem weightSpaceToPlethysm_plethysmHWEquivRange_symm (d n : ℕ)
    (y : LinearMap.range (μ.hwToPlethysm b d n)) :
    μ.weightSpaceToPlethysm b d n ((μ.plethysmHWEquivRange b d n).symm y).1 = y.1 :=
  (μ.plethysmHWEquivRange_apply_coe b d n ((μ.plethysmHWEquivRange b d n).symm y)).symm.trans
    (congrArg Subtype.val ((μ.plethysmHWEquivRange b d n).apply_symm_apply y))

end PlethysmModule
end YoungDiagram
