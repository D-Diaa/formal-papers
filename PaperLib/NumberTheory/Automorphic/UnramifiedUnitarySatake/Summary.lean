module

public import PaperLib.NumberTheory.Automorphic.UnramifiedUnitarySatake.QuasiSplitForm
public import PaperLib.NumberTheory.Automorphic.UnramifiedUnitarySatake.SplitTorusUnipotent
public import PaperLib.NumberTheory.Automorphic.UnramifiedUnitarySatake.SphericalHeckeAlgebra
public import PaperLib.NumberTheory.Automorphic.UnramifiedUnitarySatake.ConstantTermHom
public import PaperLib.NumberTheory.Automorphic.UnramifiedUnitarySatake.RelativeWeylInvariant
public import PaperLib.NumberTheory.Automorphic.UnramifiedUnitarySatake.LanglandsDualTransfer
public import PaperLib.NumberTheory.Automorphic.UnramifiedUnitarySatake.SatakeBaseChange
public import PaperLib.NumberTheory.Automorphic.UnramifiedUnitarySatake.InertCartanModulus
public import PaperLib.NumberTheory.Automorphic.UnramifiedUnitarySatake.DominantSatakeBasis
public import PaperLib.NumberTheory.Automorphic.UnramifiedUnitarySatake.SatakeMasterBridge

/-!
# Unramified Unitary Satake Transform and Langlands Dual Base Change

End-to-end headline synthesis of the Borelian root-multiplicity and inert
half-modulus structure of quasi-split unitary groups $U(n)$ attached to an unramified quadratic
extension $E_v / F_v$ ($q_{E_v} = q^2$), Cartier's full unramified spherical Satake isomorphism
onto $\mathcal{L}_r(R)^{W_0(r)} \simeq R[Z_0, \dots, Z_{r-1}]$ ($r = \lfloor n / 2 \rfloor$), and
the Langlands dual unramified base-change algebra homomorphism
$b_{E_v / F_v} : \mathcal{L}_n(R)^{S_n} \to \mathcal{L}_r(R)^{W_0(r)}$, including spherical
character compatibility with ${}^L U_n = \mathrm{GL}_n \rtimes_{\theta_n} (\mathbb{Z}/2\mathbb{Z})$
twisted conjugacy, unconditional surjectivity over every commutative ring $R$, and sharpness
(Cartier, *Proc. Sympos. Pure Math.* **33.1** (1979), 111–155, §§2.2, 3.3, 3.9, 4.1–4.2, and
Goldberg, *J. Reine Angew. Math.* **448** (1994), 65–95, §§1–2).

## Main definitions and theorems

* **Unified Borelian and Cartier Satake headline synthesis** (`Section 1`):
  `quasiSplitAntidiag_eq_inertAntiDiag`, `borelianRoot_and_splitCartan_master`,
  `cartierSatakeWeylEquiv`, `cartierSatakePolyEquiv`, `cartierSatake_master`.
* **Unramified $L$-group base change $b_{E_v / F_v}$ and $W_0(r)$-invariance** (`Section 2`):
  `glSatakeSubalgebra`, `baseChangeLaurentHom`, `dualBaseChangeCochar_pairing_eq`,
  `baseChangeLaurentHom_laurentBasis`, `liftSignsPerm`, `liftBlockPerm`,
  `baseChangeLaurentHom_mem_weylInvariant_of_mem_permInvariant`, `unramifiedBaseChangeHom`,
  `unramifiedBaseChangePolyHom`, `sphericalHeckeBaseChangeHom`,
  `canonicalSphericalHeckeBaseChangeHom`.
* **Spherical character compatibility, surjectivity, and sharpness** (`Sections 2.1–2.3`):
  `eval_unramifiedBaseChangeHom_eq_satakeBaseChangeDiag`,
  `eval_unramifiedBaseChangeHom_eq_of_isTwistedConj`,
  `eval_unramifiedBaseChangeHom_eq_of_lgroup_conj`, `glEsymmElem`,
  `unramifiedBaseChangeHom_surjective`, `unramifiedBaseChangePolyHom_surjective`,
  `not_injective_unramifiedBaseChangeHom`, `unramifiedBaseChange_two_kernel_witness`,
  `coordX_zero_not_mem_permInvariant_two`,
  `baseChangeLaurentHom_coordX_zero_not_mem_weylInvariant`, `witness_baseChange_evaluations_rat`.
-/

@[expose] public section

namespace UnramifiedUnitarySatake

open Polynomial

/-! ### 1. Unified Borelian Root-Modulus and Cartier Satake Headline Synthesis -/

section HeadlineBorelianAndCartierSynthesis

/-- Headline form identification: `QuasiSplitForm.antidiagForm` coincides identically with
`InertCartanModulus.antiDiagMat`. -/
theorem quasiSplitAntidiag_eq_inertAntiDiag (n : ℕ) (E : Type*) [Semiring E] :
    QuasiSplitForm.antidiagForm n E = InertCartanModulus.antiDiagMat n E :=
  SatakeMasterBridge.antidiagForm_eq_antiDiagMat n E

/-- **Master Borelian Root-Subgroup and Inert Half-Modulus Synthesis**: unifies the split Cartan
torus embeddings (`evenSplitTorusHom`, `oddSplitTorusHom`, `splitCartanUnitaryHom`), Borelian Lie
algebra root differentiation (`leviRootHom`, `siegelRootHom`, `longRootHom` into
`unitaryBorelUnipSubmodule`), and the base-change half-modulus square law
$(\delta_{B_{U(n)}}^{1/2}(\lambda))^2 =
\delta_{B_{\mathrm{GL}_n(E_v)}}^{1/2}(\mathrm{BC}(\lambda))$.
-/
theorem borelianRoot_and_splitCartan_master {r : ℕ} {E R : Type*} [CommRing E] [CommRing R]
    (σ : E ≃+* E) (hσ : ∀ x, σ (σ x) = x) (a : Fin r → (QuasiSplitForm.fixedSubring σ)ˣ)
    (q : Rˣ) (lam : Fin ((2 * r) / 2) → ℤ) :
    SatakeMasterBridge.splitCartanUnitaryHom (2 * r) σ hσ (fun k ↦ a ⟨k.val, by omega⟩) =
        SplitTorusUnipotent.evenSplitTorusHom r σ hσ a ∧
      SatakeMasterBridge.splitCartanUnitaryHom (2 * r + 1) σ hσ (fun k ↦ a ⟨k.val, by omega⟩) =
        SplitTorusUnipotent.oddSplitTorusHom r σ hσ a ∧
      (∀ (i j : Fin (2 * r)) (hij : i.val < j.val) (hj : j.val < (2 * r) / 2)
          (x : Multiplicative E),
        (SplitTorusUnipotent.leviRootHom σ hσ i j hij hj x).val.val - 1 ∈
          InertCartanModulus.unitaryBorelUnipSubmodule
            (QuasiSplitForm.fixedSubring σ) (2 * r)
            (SatakeMasterBridge.fixedSubringInvolution σ) ∧
        (SplitTorusUnipotent.siegelRootHom σ hσ i j hij hj x).val.val - 1 ∈
          InertCartanModulus.unitaryBorelUnipSubmodule
            (QuasiSplitForm.fixedSubring σ) (2 * r)
            (SatakeMasterBridge.fixedSubringInvolution σ)) ∧
      (∀ (i : Fin (2 * r)) (hi : i.val < (2 * r) / 2)
          (x : Multiplicative (QuasiSplitForm.traceZeroAddSubgroup σ)),
        (SplitTorusUnipotent.longRootHom σ hσ i hi x).val.val - 1 ∈
          InertCartanModulus.unitaryBorelUnipSubmodule
            (QuasiSplitForm.fixedSubring σ) (2 * r)
            (SatakeMasterBridge.fixedSubringInvolution σ)) ∧
      (InertCartanModulus.inertHalfModulusHom (2 * r) q (Multiplicative.ofAdd lam)) ^ 2 =
        InertCartanModulus.glInertHalfModulusHom (2 * r) q
          (Multiplicative.ofAdd (InertCartanModulus.baseChangeCochar (2 * r) lam)) :=
  ⟨SatakeMasterBridge.splitCartanUnitaryHom_even_eq r σ hσ a,
    SatakeMasterBridge.splitCartanUnitaryHom_odd_eq r σ hσ a,
    fun i j hij hj x ↦
      ⟨SatakeMasterBridge.leviRootHom_sub_one_mem_unitaryBorelUnip σ hσ i j hij hj x,
        SatakeMasterBridge.siegelRootHom_sub_one_mem_unitaryBorelUnip σ hσ i j hij hj x⟩,
    fun i hi x ↦ SatakeMasterBridge.longRootHom_sub_one_mem_unitaryBorelUnip σ hσ i hi x,
    (SatakeMasterBridge.inertHalfModulus_borel_synthesis (2 * r) q lam).2.2.2.2⟩

/-- Headline re-export of **Cartier's Unramified Unitary Satake Isomorphism** onto
`RelativeWeylInvariant.weylInvariantSubalgebra (n / 2) R` (Cartier 1979 Theorem 4.1). -/
noncomputable def cartierSatakeWeylEquiv {G : Type*} [Group G] {K M N : Subgroup G}
    {R : Type*} [CommRing R] [(ConstantTermHom.leviCompact K M).Normal]
    (hnorm : ∀ m ∈ M, ∀ u ∈ N, m * u * m⁻¹ ∈ N)
    (hdecomp : ∀ g : G, ∃ m ∈ M, ∃ u ∈ N, ∃ k ∈ K, g = m * u * k)
    (hinter : ∀ ⦃m : G⦄, m ∈ M → ∀ ⦃u : G⦄, u ∈ N → m * u ∈ K → m ∈ K) (n : ℕ) (q : Rˣ)
    (e_M : M ⧸ ConstantTermHom.leviCompact K M ≃* Multiplicative (Fin (n / 2) → ℤ))
    (T : Module.Basis (DominantSatakeBasis.DomCochar (n / 2)) R
      (SphericalHeckeAlgebra.SphericalHecke G K R))
    (hW : ∀ μ, SatakeMasterBridge.unitaryTorusSatakeHom hnorm hdecomp hinter n q e_M (T μ) ∈
      RelativeWeylInvariant.weylInvariantSubalgebra (n / 2) R)
    (htri : DominantSatakeBasis.IsSatakeTriangular n q
      (fun μ ↦ SatakeMasterBridge.weylInvariantBridgeEquiv (n / 2) R
        ⟨SatakeMasterBridge.unitaryTorusSatakeHom hnorm hdecomp hinter n q e_M (T μ), hW μ⟩)) :
    SphericalHeckeAlgebra.SphericalHecke G K R ≃ₐ[R]
      RelativeWeylInvariant.weylInvariantSubalgebra (n / 2) R :=
  SatakeMasterBridge.unitarySatakeWeylAlgEquiv hnorm hdecomp hinter n q e_M T hW htri

/-- Headline re-export of **Cartier's Polynomial Satake Isomorphism** onto
`MvPolynomial (Fin (n / 2)) R`. -/
noncomputable def cartierSatakePolyEquiv {G : Type*} [Group G] {K M N : Subgroup G}
    {R : Type*} [CommRing R] [(ConstantTermHom.leviCompact K M).Normal]
    (hnorm : ∀ m ∈ M, ∀ u ∈ N, m * u * m⁻¹ ∈ N)
    (hdecomp : ∀ g : G, ∃ m ∈ M, ∃ u ∈ N, ∃ k ∈ K, g = m * u * k)
    (hinter : ∀ ⦃m : G⦄, m ∈ M → ∀ ⦃u : G⦄, u ∈ N → m * u ∈ K → m ∈ K) (n : ℕ) (q : Rˣ)
    (e_M : M ⧸ ConstantTermHom.leviCompact K M ≃* Multiplicative (Fin (n / 2) → ℤ))
    (T : Module.Basis (DominantSatakeBasis.DomCochar (n / 2)) R
      (SphericalHeckeAlgebra.SphericalHecke G K R))
    (hW : ∀ μ, SatakeMasterBridge.unitaryTorusSatakeHom hnorm hdecomp hinter n q e_M (T μ) ∈
      RelativeWeylInvariant.weylInvariantSubalgebra (n / 2) R)
    (htri : DominantSatakeBasis.IsSatakeTriangular n q
      (fun μ ↦ SatakeMasterBridge.weylInvariantBridgeEquiv (n / 2) R
        ⟨SatakeMasterBridge.unitaryTorusSatakeHom hnorm hdecomp hinter n q e_M (T μ), hW μ⟩)) :
    SphericalHeckeAlgebra.SphericalHecke G K R ≃ₐ[R] MvPolynomial (Fin (n / 2)) R :=
  SatakeMasterBridge.unitarySatakePolyAlgEquiv hnorm hdecomp hinter n q e_M T hW htri

/-- **Master Rank-$1$ Macdonald–Cartier and Canonical Satake Summary**: links
`DominantSatakeBasis.{u2SphericalHeckePoly, u3SphericalHeckePoly}` with
`RelativeWeylInvariant.{joukowskyLaurentEquiv, joukowskyTorusEquiv}` and the canonical spherical
Hecke model `SatakeMasterBridge.canonicalUnitarySatakePolyEquiv`. -/
theorem cartierSatake_master (n : ℕ) {R : Type*} [CommRing R] (q : Rˣ) :
    Function.Bijective (SatakeMasterBridge.canonicalUnitarySatakePolyEquiv n R) ∧
      Function.Bijective (SatakeMasterBridge.u2MacdonaldJoukowskyEquiv q) ∧
      Function.Bijective (SatakeMasterBridge.u3MacdonaldJoukowskyEquiv q) ∧
      ((RelativeWeylInvariant.joukowskyLaurentEquiv R
        (Polynomial.C (q : R) * Polynomial.X + Polynomial.C ((q : R) - 1)) :
          RelativeWeylInvariant.laurentSelfReciprocalSubalgebra R) : LaurentPolynomial R) =
        DominantSatakeBasis.u2SphericalHeckePoly (q : R) ∧
      ((RelativeWeylInvariant.joukowskyLaurentEquiv R
        (Polynomial.C ((q : R) ^ 2) * Polynomial.X + Polynomial.C ((q : R) - 1)) :
          RelativeWeylInvariant.laurentSelfReciprocalSubalgebra R) : LaurentPolynomial R) =
        DominantSatakeBasis.u3SphericalHeckePoly (q : R) :=
  ⟨(SatakeMasterBridge.canonicalUnitarySatakePolyEquiv n R).bijective,
    (SatakeMasterBridge.u2MacdonaldJoukowskyEquiv q).bijective,
    (SatakeMasterBridge.u3MacdonaldJoukowskyEquiv q).bijective,
    SatakeMasterBridge.joukowskyLaurentEquiv_u2Poly (q : R),
    SatakeMasterBridge.joukowskyLaurentEquiv_u3Poly (q : R)⟩

end HeadlineBorelianAndCartierSynthesis

/-! ### 2. Unramified $L$-Group Base Change Homomorphism, Character Transfer, and Surjectivity -/

section UnramifiedBaseChange

/-- The $\mathrm{GL}_n(E_v)$ Satake subalgebra $\mathcal{L}_n(R)^{S_n}$. -/
noncomputable abbrev glSatakeSubalgebra (n : ℕ) (R : Type*) [CommRing R] :
    Subalgebra R (RelativeWeylInvariant.TorusLaurent n R) :=
  RelativeWeylInvariant.permInvariantSubalgebra n R

/-- Unit tuple in `(TorusLaurent (n / 2) R)ˣ` sending $k < \lfloor n/2 \rfloor$ to $X_k$,
$\mathrm{rev}(k)$ to $X_k^{-1}$, and the odd middle index to $1$. -/
noncomputable def baseChangeLaurentUnits (n : ℕ) (R : Type*) [CommRing R] (i : Fin n) :
    (RelativeWeylInvariant.TorusLaurent (n / 2) R)ˣ :=
  if h : (i : ℕ) < n / 2 then RelativeWeylInvariant.coordXUnit R ⟨i.val, h⟩
  else if h' : (Fin.rev i : ℕ) < n / 2 then
    (RelativeWeylInvariant.coordXUnit R ⟨(Fin.rev i).val, h'⟩)⁻¹
  else 1

/-- Dual base-change $R$-algebra homomorphism `TorusLaurent n R →ₐ[R] TorusLaurent (n / 2) R`. -/
noncomputable def baseChangeLaurentHom (n : ℕ) (R : Type*) [CommRing R] :
    RelativeWeylInvariant.TorusLaurent n R →ₐ[R] RelativeWeylInvariant.TorusLaurent (n / 2) R :=
  RelativeWeylInvariant.evalTorusLaurent (baseChangeLaurentUnits n R)

/-- On $k < \lfloor n/2 \rfloor$, `baseChangeLaurentHom` sends `coordX` to `coordX k`. -/
@[simp]
theorem baseChangeLaurentHom_coordX_castLE (n : ℕ) (R : Type*) [CommRing R] (k : Fin (n / 2)) :
    baseChangeLaurentHom n R
      (RelativeWeylInvariant.coordX (Fin.castLE (Nat.div_le_self n 2) k)) =
      RelativeWeylInvariant.coordX k := by
  rw [baseChangeLaurentHom, RelativeWeylInvariant.evalTorusLaurent_coordX]
  have hk : ((Fin.castLE (Nat.div_le_self n 2) k : Fin n) : ℕ) < n / 2 := k.isLt
  simp only [baseChangeLaurentUnits, hk, ↓reduceDIte]
  rfl

/-- On $\mathrm{rev}(k)$ ($k < \lfloor n/2 \rfloor$), `baseChangeLaurentHom` sends `coordX` to
`coordXInv k`. -/
@[simp]
theorem baseChangeLaurentHom_coordX_rev_castLE (n : ℕ) (R : Type*) [CommRing R] (k : Fin (n / 2)) :
    baseChangeLaurentHom n R
      (RelativeWeylInvariant.coordX (Fin.rev (Fin.castLE (Nat.div_le_self n 2) k))) =
      RelativeWeylInvariant.coordXInv k := by
  rw [baseChangeLaurentHom, RelativeWeylInvariant.evalTorusLaurent_coordX]
  let idx : Fin n := Fin.rev (Fin.castLE (Nat.div_le_self n 2) k)
  have hnot : ¬ (idx : ℕ) < n / 2 := by
    rw [Fin.val_rev, Fin.val_castLE]
    have hk2 := k.isLt
    omega
  have hrev : (Fin.rev idx : ℕ) < n / 2 := by simp [idx]
  simp only [baseChangeLaurentUnits, idx, hnot, hrev, ↓reduceDIte]
  have heq : (⟨(Fin.rev idx).val, hrev⟩ : Fin (n / 2)) = k := by
    ext
    simp [idx]
  rw [heq]
  rfl

/-- At the middle coordinate $i = r$ in odd dimension $n = 2r + 1$, `baseChangeLaurentHom` maps
`coordX ⟨r, _⟩` to `1`. -/
@[simp]
theorem baseChangeLaurentHom_coordX_odd_mid (r : ℕ) (R : Type*) [CommRing R] :
    baseChangeLaurentHom (2 * r + 1) R (RelativeWeylInvariant.coordX ⟨r, by omega⟩) = 1 := by
  rw [baseChangeLaurentHom, RelativeWeylInvariant.evalTorusLaurent_coordX]
  let mid : Fin (2 * r + 1) := ⟨r, by omega⟩
  have hn1 : ¬ (mid : ℕ) < (2 * r + 1) / 2 := by
    change ¬ r < (2 * r + 1) / 2
    omega
  have hn2 : ¬ (Fin.rev mid : ℕ) < (2 * r + 1) / 2 := by
    rw [Fin.val_rev]
    change ¬ 2 * r + 1 - (r + 1) < (2 * r + 1) / 2
    omega
  simp only [baseChangeLaurentUnits, mid, hn1, hn2, ↓reduceDIte, Units.val_one]

private def lowerFinset (n : ℕ) : Finset (Fin n) :=
  Finset.univ.map ⟨Fin.castLE (Nat.div_le_self n 2), Fin.castLE_injective _⟩

private def upperFinset (n : ℕ) : Finset (Fin n) :=
  (lowerFinset n).map ⟨Fin.rev, Fin.rev_injective⟩

private def midFinset (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ ¬ (i : ℕ) < n / 2 ∧ ¬ (Fin.rev i : ℕ) < n / 2

private lemma mem_lowerFinset (n : ℕ) {i : Fin n} : i ∈ lowerFinset n ↔ (i : ℕ) < n / 2 := by
  refine ⟨fun h ↦ ?_, fun hi ↦ Finset.mem_map.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, rfl⟩⟩
  rcases Finset.mem_map.mp h with ⟨k, _, rfl⟩
  exact k.isLt

private lemma mem_upperFinset (n : ℕ) {i : Fin n} :
    i ∈ upperFinset n ↔ (Fin.rev i : ℕ) < n / 2 := by
  refine ⟨fun h ↦ ?_,
    fun hi ↦ Finset.mem_map.mpr ⟨Fin.rev i, (mem_lowerFinset n).mpr hi, Fin.rev_rev i⟩⟩
  rcases Finset.mem_map.mp h with ⟨j, hj, rfl⟩
  simpa using (mem_lowerFinset n).mp hj

@[to_additive]
private lemma prod_fin_pair_rev (n : ℕ) {M : Type*} [CommMonoid M] (f : Fin n → M) :
    (∏ i : Fin n, f i) = (∏ i ∈ midFinset n, f i) *
      ∏ k : Fin (n / 2),
        (f (Fin.castLE (Nat.div_le_self n 2) k) *
          f (Fin.rev (Fin.castLE (Nat.div_le_self n 2) k))) := by
  have hd1 : Disjoint (lowerFinset n) (upperFinset n) := Finset.disjoint_left.mpr fun i h1 h2 ↦ by
    have l1 := (mem_lowerFinset n).mp h1
    have l2 := (mem_upperFinset n).mp h2
    rw [Fin.val_rev] at l2
    omega
  have hd2 : Disjoint (lowerFinset n ∪ upperFinset n) (midFinset n) :=
    Finset.disjoint_left.mpr fun i hu hm ↦ by
      rcases Finset.mem_union.mp hu with h1 | h2
      · exact (Finset.mem_filter.mp hm).2.1 ((mem_lowerFinset n).mp h1)
      · exact (Finset.mem_filter.mp hm).2.2 ((mem_upperFinset n).mp h2)
  have huniv : (Finset.univ : Finset (Fin n)) = lowerFinset n ∪ upperFinset n ∪ midFinset n := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, mem_lowerFinset, mem_upperFinset,
      midFinset, Finset.mem_filter, true_and, true_iff]
    tauto
  rw [huniv, Finset.prod_union hd2, Finset.prod_union hd1, mul_comm _ (∏ i ∈ midFinset n, f i),
    upperFinset, lowerFinset, Finset.prod_map, Finset.prod_map, Finset.prod_map,
    ← Finset.prod_mul_distrib]
  rfl

/-- Dual character projection $\mathrm{BC}^*(\mu)_k = \mu_k - \mu_{\mathrm{rev}(k)}$. -/
def dualBaseChangeCochar (n : ℕ) (μ : Fin n → ℤ) (k : Fin (n / 2)) : ℤ :=
  μ (Fin.castLE (Nat.div_le_self n 2) k) - μ (Fin.rev (Fin.castLE (Nat.div_le_self n 2) k))

/-- Lattice pairing duality $\sum_{i=0}^{n-1} \mu_i \,\mathrm{BC}(\lambda)_i =
\sum_{k=0}^{\lfloor n/2 \rfloor - 1} (\mu_k - \mu_{\mathrm{rev}(k)}) \lambda_k$. -/
theorem dualBaseChangeCochar_pairing_eq (n : ℕ) (μ : Fin n → ℤ) (lam : Fin (n / 2) → ℤ) :
    (∑ i : Fin n, μ i * InertCartanModulus.baseChangeCochar n lam i) =
      ∑ k : Fin (n / 2), dualBaseChangeCochar n μ k * lam k := by
  rw [sum_fin_pair_rev]
  have hmid : (∑ i ∈ midFinset n, μ i * InertCartanModulus.baseChangeCochar n lam i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
      have hb0 : InertCartanModulus.baseChangeCochar n lam i = 0 := by
        change (if h : (i : ℕ) < n / 2 then _
          else if h' : (Fin.rev i : ℕ) < n / 2 then _ else 0) = 0
        simp only [h1, h2, ↓reduceDIte]
      rw [hb0, mul_zero]
  rw [hmid, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hbc : InertCartanModulus.baseChangeCochar n lam (Fin.castLE (Nat.div_le_self n 2) k) =
      lam k := by
    have hk : ((Fin.castLE (Nat.div_le_self n 2) k : Fin n) : ℕ) < n / 2 := k.isLt
    change (if h : ((Fin.castLE (Nat.div_le_self n 2) k : Fin n) : ℕ) < n / 2 then lam ⟨k.val, h⟩
      else _) = lam k
    simp only [hk, ↓reduceDIte]
  rw [InertCartanModulus.baseChangeCochar_rev, hbc, dualBaseChangeCochar]
  ring

/-- `dualBaseChangeCochar n` sends the zero character to `0`. -/
@[simp]
theorem dualBaseChangeCochar_zero (n : ℕ) : dualBaseChangeCochar n 0 = 0 :=
  funext fun _ ↦ sub_zero 0

/-- Action of `baseChangeLaurentHom` on pure basis characters `laurentBasis R μ`. -/
theorem baseChangeLaurentHom_laurentBasis (n : ℕ) (R : Type*) [CommRing R] (μ : Fin n → ℤ) :
    baseChangeLaurentHom n R (RelativeWeylInvariant.laurentBasis R μ) =
      RelativeWeylInvariant.laurentBasis R (dualBaseChangeCochar n μ) := by
  rw [baseChangeLaurentHom, RelativeWeylInvariant.evalTorusLaurent_laurentBasis,
    RelativeWeylInvariant.laurentBasis_eq_prod_coordXUnit_zpow, prod_fin_pair_rev]
  have hmid : (∏ i ∈ midFinset n, (((baseChangeLaurentUnits n R i ^ μ i :
      (RelativeWeylInvariant.TorusLaurent (n / 2) R)ˣ)) :
      RelativeWeylInvariant.TorusLaurent (n / 2) R)) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
      have hu1 : baseChangeLaurentUnits n R i = 1 := by
        simp only [baseChangeLaurentUnits, h1, h2, ↓reduceDIte]
      rw [hu1, one_zpow, Units.val_one]
  rw [hmid, one_mul]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hu_lt : baseChangeLaurentUnits n R (Fin.castLE (Nat.div_le_self n 2) k) =
      RelativeWeylInvariant.coordXUnit R k := by
    have hk : ((Fin.castLE (Nat.div_le_self n 2) k : Fin n) : ℕ) < n / 2 := k.isLt
    simp only [baseChangeLaurentUnits, hk, ↓reduceDIte]
    rfl
  have hu_rev : baseChangeLaurentUnits n R (Fin.rev (Fin.castLE (Nat.div_le_self n 2) k)) =
      (RelativeWeylInvariant.coordXUnit R k)⁻¹ := by
    let idx : Fin n := Fin.rev (Fin.castLE (Nat.div_le_self n 2) k)
    have hn1 : ¬ (idx : ℕ) < n / 2 := by
      rw [Fin.val_rev, Fin.val_castLE]
      have hk2 := k.isLt
      omega
    have hr1 : (Fin.rev idx : ℕ) < n / 2 := by simp [idx]
    simp only [baseChangeLaurentUnits, idx, hn1, hr1, ↓reduceDIte]
    congr 2
    ext
    simp
  rw [hu_lt, hu_rev, ← Units.val_mul, inv_zpow, ← zpow_neg, ← zpow_add, ← sub_eq_add_neg]
  rfl

/-- Underlying map of `liftSignsPerm`. -/
def liftSignsPermFun (n : ℕ) (ε : Fin (n / 2) → Bool) (i : Fin n) : Fin n :=
  if h : (i : ℕ) < n / 2 then if ε ⟨i.val, h⟩ then Fin.rev i else i
  else if h' : (Fin.rev i : ℕ) < n / 2 then if ε ⟨(Fin.rev i).val, h'⟩ then Fin.rev i else i
  else i

/-- Involutivity of `liftSignsPermFun n ε`. -/
theorem liftSignsPermFun_involutive (n : ℕ) (ε : Fin (n / 2) → Bool) (i : Fin n) :
    liftSignsPermFun n ε (liftSignsPermFun n ε i) = i := by
  have hlt : ∀ (x : Fin n) (hx : (x : ℕ) < n / 2),
      liftSignsPermFun n ε x = if ε ⟨x.val, hx⟩ then Fin.rev x else x := fun x hx ↦ by
    simp only [liftSignsPermFun, hx, ↓reduceDIte]
  have hrev_lt : ∀ (x : Fin n) (hnx : ¬ (x : ℕ) < n / 2) (hrx : (Fin.rev x : ℕ) < n / 2),
      liftSignsPermFun n ε x = if ε ⟨(Fin.rev x).val, hrx⟩ then Fin.rev x else x :=
    fun x hnx hrx ↦ by simp only [liftSignsPermFun, hnx, hrx, ↓reduceDIte]
  by_cases h1 : (i : ℕ) < n / 2
  · rw [hlt i h1]
    rcases Bool.dichotomy (ε ⟨i.val, h1⟩) with hε | hε
    · simp only [hε, Bool.false_eq_true, ↓reduceIte, hlt i h1]
    · simp only [hε, ↓reduceIte]
      have hn : ¬ (Fin.rev i : ℕ) < n / 2 := by
        rw [Fin.val_rev]
        omega
      have hrr : (Fin.rev (Fin.rev i) : ℕ) < n / 2 := by simpa using h1
      rw [hrev_lt (Fin.rev i) hn hrr]
      have hε' : ε ⟨(Fin.rev (Fin.rev i)).val, hrr⟩ = true := by simpa using hε
      rw [hε']
      simp only [↓reduceIte, Fin.rev_rev]
  · by_cases h2 : (Fin.rev i : ℕ) < n / 2
    · rw [hrev_lt i h1 h2]
      rcases Bool.dichotomy (ε ⟨(Fin.rev i).val, h2⟩) with hε | hε
      · simp only [hε, Bool.false_eq_true, ↓reduceIte, hrev_lt i h1 h2]
      · simp only [hε, ↓reduceIte, hlt (Fin.rev i) h2, Fin.rev_rev]
    · have hmid : liftSignsPermFun n ε i = i := by simp only [liftSignsPermFun, h1, h2, ↓reduceDIte]
      rw [hmid, hmid]

/-- Permutation in $S_n$ lifting $\varepsilon : \mathrm{Fin}\,(n/2) \to \mathrm{Bool}$. -/
def liftSignsPerm (n : ℕ) (ε : Fin (n / 2) → Bool) : Equiv.Perm (Fin n) where
  toFun := liftSignsPermFun n ε
  invFun := liftSignsPermFun n ε
  left_inv := liftSignsPermFun_involutive n ε
  right_inv := liftSignsPermFun_involutive n ε

/-- Underlying map of `liftBlockPerm`. -/
def liftBlockPermFun (n : ℕ) (σ : Equiv.Perm (Fin (n / 2))) (i : Fin n) : Fin n :=
  if h : (i : ℕ) < n / 2 then Fin.castLE (Nat.div_le_self n 2) (σ ⟨i.val, h⟩)
  else if h' : (Fin.rev i : ℕ) < n / 2 then
    Fin.rev (Fin.castLE (Nat.div_le_self n 2) (σ ⟨(Fin.rev i).val, h'⟩))
  else i

/-- Left-inverse law for `liftBlockPermFun`. -/
theorem liftBlockPermFun_comp_symm (n : ℕ) (σ : Equiv.Perm (Fin (n / 2))) (i : Fin n) :
    liftBlockPermFun n σ.symm (liftBlockPermFun n σ i) = i := by
  by_cases h1 : (i : ℕ) < n / 2
  · have hσ : ((Fin.castLE (Nat.div_le_self n 2) (σ ⟨i.val, h1⟩) : Fin n) : ℕ) < n / 2 :=
      (σ ⟨i.val, h1⟩).isLt
    simp only [liftBlockPermFun, h1, hσ, ↓reduceDIte]
    have hk : (⟨(Fin.castLE (Nat.div_le_self n 2) (σ ⟨i.val, h1⟩)).val, hσ⟩ : Fin (n / 2)) =
        σ ⟨i.val, h1⟩ := rfl
    rw [hk, Equiv.symm_apply_apply]
    rfl
  · by_cases h2 : (Fin.rev i : ℕ) < n / 2
    · let y := Fin.rev (Fin.castLE (Nat.div_le_self n 2) (σ ⟨(Fin.rev i).val, h2⟩))
      have hy1 : ¬ (y : ℕ) < n / 2 := by
        rw [Fin.val_rev, Fin.val_castLE]
        have hs := (σ ⟨(Fin.rev i).val, h2⟩).isLt
        omega
      have hy2 : (Fin.rev y : ℕ) < n / 2 := by simp [y]
      have hfst : liftBlockPermFun n σ i = y := by
        simp only [liftBlockPermFun, h1, h2, ↓reduceDIte]
        rfl
      rw [hfst]
      simp only [liftBlockPermFun, hy1, hy2, ↓reduceDIte]
      have hk : (⟨(Fin.rev y).val, hy2⟩ : Fin (n / 2)) = σ ⟨(Fin.rev i).val, h2⟩ := by
        ext
        simp [y]
      rw [hk, Equiv.symm_apply_apply]
      exact Fin.rev_rev i
    · simp only [liftBlockPermFun, h1, h2, ↓reduceDIte]

/-- Permutation in $S_n$ lifting $\sigma \in S_{\lfloor n/2 \rfloor}$ symmetrically. -/
def liftBlockPerm (n : ℕ) (σ : Equiv.Perm (Fin (n / 2))) : Equiv.Perm (Fin n) where
  toFun := liftBlockPermFun n σ
  invFun := liftBlockPermFun n σ.symm
  left_inv := liftBlockPermFun_comp_symm n σ
  right_inv i := by simpa using liftBlockPermFun_comp_symm n σ.symm i

/-- Sign flips in $W_0(\lfloor n/2 \rfloor)$ intertwine with `liftSignsPerm n ε ∈ S_n` along
`baseChangeLaurentHom n R`. -/
theorem weylAlgEquiv_ofSigns_baseChangeLaurentHom (n : ℕ) (R : Type*) [CommRing R]
    (ε : Fin (n / 2) → Bool) (F : RelativeWeylInvariant.TorusLaurent n R) :
    RelativeWeylInvariant.weylAlgEquiv (RelativeWeylInvariant.ofSigns ε)
      (baseChangeLaurentHom n R F) =
      baseChangeLaurentHom n R
        (RelativeWeylInvariant.weylAlgEquiv
          (RelativeWeylInvariant.ofPerm (liftSignsPerm n ε)) F) := by
  let φ₁ := (RelativeWeylInvariant.weylAlgEquiv (RelativeWeylInvariant.ofSigns ε)).toAlgHom.comp
    (baseChangeLaurentHom n R)
  let φ₂ := (baseChangeLaurentHom n R).comp
    (RelativeWeylInvariant.weylAlgEquiv (RelativeWeylInvariant.ofPerm (liftSignsPerm n ε))).toAlgHom
  suffices h : φ₁ = φ₂ from AlgHom.congr_fun h F
  have hu : ∀ i : Fin n, φ₁ (RelativeWeylInvariant.coordX (R := R) i) =
      φ₂ (RelativeWeylInvariant.coordX (R := R) i) := fun i ↦ by
    change RelativeWeylInvariant.weylAlgEquiv (RelativeWeylInvariant.ofSigns ε)
        (baseChangeLaurentHom n R (RelativeWeylInvariant.coordX (R := R) i)) =
      baseChangeLaurentHom n R (RelativeWeylInvariant.weylAlgEquiv
        (RelativeWeylInvariant.ofPerm (liftSignsPerm n ε))
        (RelativeWeylInvariant.coordX (R := R) i))
    have hrhs : RelativeWeylInvariant.weylAlgEquiv (R := R)
        (RelativeWeylInvariant.ofPerm (liftSignsPerm n ε))
        (RelativeWeylInvariant.coordX (R := R) i) =
        RelativeWeylInvariant.coordX (R := R) (liftSignsPerm n ε i) := by
      change RelativeWeylInvariant.weylAlgEquiv _
        (RelativeWeylInvariant.laurentBasis R (RelativeWeylInvariant.basisCochar i)) = _
      rw [RelativeWeylInvariant.weylAlgEquiv_laurentBasis,
        RelativeWeylInvariant.ofPerm_smul_basisCochar]
      rfl
    rw [hrhs]
    by_cases h1 : (i : ℕ) < n / 2
    · let k : Fin (n / 2) := ⟨i.val, h1⟩
      have hi_eq : i = Fin.castLE (Nat.div_le_self n 2) k := rfl
      have hperm : liftSignsPerm n ε i =
          if ε k then Fin.rev (Fin.castLE (Nat.div_le_self n 2) k)
          else Fin.castLE (Nat.div_le_self n 2) k := by
        change liftSignsPermFun n ε i = _
        simp only [liftSignsPermFun, h1, ↓reduceDIte]
        rfl
      rw [hperm, hi_eq, baseChangeLaurentHom_coordX_castLE]
      change RelativeWeylInvariant.weylAlgEquiv (RelativeWeylInvariant.ofSigns ε)
        (RelativeWeylInvariant.laurentBasis R (RelativeWeylInvariant.basisCochar k)) = _
      rw [RelativeWeylInvariant.weylAlgEquiv_laurentBasis,
        RelativeWeylInvariant.ofSigns_smul_basisCochar]
      rcases Bool.dichotomy (ε k) with hε | hε
      · rw [hε]
        simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
        rw [baseChangeLaurentHom_coordX_castLE]
        rfl
      · rw [hε]
        simp only [Bool.cond_true, ↓reduceIte]
        rw [baseChangeLaurentHom_coordX_rev_castLE]
        rfl
    · by_cases h2 : (Fin.rev i : ℕ) < n / 2
      · let k : Fin (n / 2) := ⟨(Fin.rev i).val, h2⟩
        have hi_eq : i = Fin.rev (Fin.castLE (Nat.div_le_self n 2) k) := (Fin.rev_rev i).symm
        have hperm : liftSignsPerm n ε i =
            if ε k then Fin.castLE (Nat.div_le_self n 2) k
            else Fin.rev (Fin.castLE (Nat.div_le_self n 2) k) := by
          change liftSignsPermFun n ε i = _
          simp only [liftSignsPermFun, h1, h2, ↓reduceDIte]
          change (if ε k then i.rev else i) = _
          rcases Bool.dichotomy (ε k) with hε | hε
          · simp only [hε, Bool.false_eq_true, ↓reduceIte, hi_eq]
          · simp only [hε, ↓reduceIte, hi_eq, Fin.rev_rev]
        rw [hperm, hi_eq, baseChangeLaurentHom_coordX_rev_castLE]
        change RelativeWeylInvariant.weylAlgEquiv (RelativeWeylInvariant.ofSigns ε)
          (RelativeWeylInvariant.laurentBasis R (-RelativeWeylInvariant.basisCochar k)) = _
        rw [RelativeWeylInvariant.weylAlgEquiv_laurentBasis, smul_neg,
          RelativeWeylInvariant.ofSigns_smul_basisCochar]
        rcases Bool.dichotomy (ε k) with hε | hε
        · rw [hε]
          simp only [Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
          rw [baseChangeLaurentHom_coordX_rev_castLE]
          rfl
        · rw [hε]
          simp only [Bool.cond_true, neg_neg, ↓reduceIte]
          rw [baseChangeLaurentHom_coordX_castLE]
          rfl
      · have hperm : liftSignsPerm n ε i = i := by
          change liftSignsPermFun n ε i = i
          simp only [liftSignsPermFun, h1, h2, ↓reduceDIte]
        have hc1 : baseChangeLaurentHom n R (RelativeWeylInvariant.coordX (R := R) i) = 1 := by
          rw [baseChangeLaurentHom, RelativeWeylInvariant.evalTorusLaurent_coordX]
          simp only [baseChangeLaurentUnits, h1, h2, ↓reduceDIte, Units.val_one]
        rw [hperm, hc1, map_one]
  let u := (RelativeWeylInvariant.torusLaurentUniversalEquiv n R
    (RelativeWeylInvariant.TorusLaurent (n / 2) R)).symm φ₂
  have hu2 : ∀ i : Fin n, φ₂ (RelativeWeylInvariant.coordX (R := R) i) = (u i : _) := fun _ ↦ rfl
  exact (RelativeWeylInvariant.evalTorusLaurent_unique (fun i ↦ (hu i).trans (hu2 i))).trans
    (RelativeWeylInvariant.evalTorusLaurent_unique hu2).symm

/-- Coordinate permutations in $W_0(\lfloor n/2 \rfloor)$ intertwine with `liftBlockPerm n σ ∈ S_n`
along `baseChangeLaurentHom n R`. -/
theorem weylAlgEquiv_ofPerm_baseChangeLaurentHom (n : ℕ) (R : Type*) [CommRing R]
    (σ : Equiv.Perm (Fin (n / 2))) (F : RelativeWeylInvariant.TorusLaurent n R) :
    RelativeWeylInvariant.weylAlgEquiv (RelativeWeylInvariant.ofPerm σ)
      (baseChangeLaurentHom n R F) =
      baseChangeLaurentHom n R
        (RelativeWeylInvariant.weylAlgEquiv
          (RelativeWeylInvariant.ofPerm (liftBlockPerm n σ)) F) := by
  let φ₁ := (RelativeWeylInvariant.weylAlgEquiv (RelativeWeylInvariant.ofPerm σ)).toAlgHom.comp
    (baseChangeLaurentHom n R)
  let φ₂ := (baseChangeLaurentHom n R).comp
    (RelativeWeylInvariant.weylAlgEquiv (RelativeWeylInvariant.ofPerm (liftBlockPerm n σ))).toAlgHom
  suffices h : φ₁ = φ₂ from AlgHom.congr_fun h F
  have hu : ∀ i : Fin n, φ₁ (RelativeWeylInvariant.coordX (R := R) i) =
      φ₂ (RelativeWeylInvariant.coordX (R := R) i) := fun i ↦ by
    change RelativeWeylInvariant.weylAlgEquiv (RelativeWeylInvariant.ofPerm σ)
        (baseChangeLaurentHom n R (RelativeWeylInvariant.coordX (R := R) i)) =
      baseChangeLaurentHom n R (RelativeWeylInvariant.weylAlgEquiv
        (RelativeWeylInvariant.ofPerm (liftBlockPerm n σ))
        (RelativeWeylInvariant.coordX (R := R) i))
    have hrhs : RelativeWeylInvariant.weylAlgEquiv (R := R)
        (RelativeWeylInvariant.ofPerm (liftBlockPerm n σ))
        (RelativeWeylInvariant.coordX (R := R) i) =
        RelativeWeylInvariant.coordX (R := R) (liftBlockPerm n σ i) := by
      change RelativeWeylInvariant.weylAlgEquiv _
        (RelativeWeylInvariant.laurentBasis R (RelativeWeylInvariant.basisCochar i)) = _
      rw [RelativeWeylInvariant.weylAlgEquiv_laurentBasis,
        RelativeWeylInvariant.ofPerm_smul_basisCochar]
      rfl
    rw [hrhs]
    by_cases h1 : (i : ℕ) < n / 2
    · let k : Fin (n / 2) := ⟨i.val, h1⟩
      have hi_eq : i = Fin.castLE (Nat.div_le_self n 2) k := rfl
      have hbp : liftBlockPerm n σ i = Fin.castLE (Nat.div_le_self n 2) (σ k) := by
        change liftBlockPermFun n σ i = _
        simp only [liftBlockPermFun, h1, ↓reduceDIte]
        rfl
      rw [hbp, hi_eq, baseChangeLaurentHom_coordX_castLE, baseChangeLaurentHom_coordX_castLE]
      change RelativeWeylInvariant.weylAlgEquiv _
        (RelativeWeylInvariant.laurentBasis R (RelativeWeylInvariant.basisCochar k)) = _
      rw [RelativeWeylInvariant.weylAlgEquiv_laurentBasis,
        RelativeWeylInvariant.ofPerm_smul_basisCochar]
      rfl
    · by_cases h2 : (Fin.rev i : ℕ) < n / 2
      · let k : Fin (n / 2) := ⟨(Fin.rev i).val, h2⟩
        have hi_eq : i = Fin.rev (Fin.castLE (Nat.div_le_self n 2) k) := (Fin.rev_rev i).symm
        have hbp : liftBlockPerm n σ i = Fin.rev (Fin.castLE (Nat.div_le_self n 2) (σ k)) := by
          change liftBlockPermFun n σ i = _
          simp only [liftBlockPermFun, h1, h2, ↓reduceDIte]
          rfl
        rw [hbp, hi_eq, baseChangeLaurentHom_coordX_rev_castLE,
          baseChangeLaurentHom_coordX_rev_castLE]
        change RelativeWeylInvariant.weylAlgEquiv _
          (RelativeWeylInvariant.laurentBasis R (-RelativeWeylInvariant.basisCochar k)) = _
        rw [RelativeWeylInvariant.weylAlgEquiv_laurentBasis, smul_neg,
          RelativeWeylInvariant.ofPerm_smul_basisCochar]
        rfl
      · have hbp : liftBlockPerm n σ i = i := by
          change liftBlockPermFun n σ i = i
          simp only [liftBlockPermFun, h1, h2, ↓reduceDIte]
        have hc1 : baseChangeLaurentHom n R (RelativeWeylInvariant.coordX (R := R) i) = 1 := by
          rw [baseChangeLaurentHom, RelativeWeylInvariant.evalTorusLaurent_coordX]
          simp only [baseChangeLaurentUnits, h1, h2, ↓reduceDIte, Units.val_one]
        rw [hbp, hc1, map_one]
  let u := (RelativeWeylInvariant.torusLaurentUniversalEquiv n R
    (RelativeWeylInvariant.TorusLaurent (n / 2) R)).symm φ₂
  have hu2 : ∀ i : Fin n, φ₂ (RelativeWeylInvariant.coordX (R := R) i) = (u i : _) := fun _ ↦ rfl
  exact (RelativeWeylInvariant.evalTorusLaurent_unique (fun i ↦ (hu i).trans (hu2 i))).trans
    (RelativeWeylInvariant.evalTorusLaurent_unique hu2).symm

/-- **Unramified Dual Base-Change Invariance Theorem**: `baseChangeLaurentHom n R` maps every
$S_n$-invariant Laurent polynomial into `weylInvariantSubalgebra (n / 2) R`. -/
theorem baseChangeLaurentHom_mem_weylInvariant_of_mem_permInvariant
    (n : ℕ) (R : Type*) [CommRing R] {F : RelativeWeylInvariant.TorusLaurent n R}
    (hF : F ∈ RelativeWeylInvariant.permInvariantSubalgebra n R) :
    baseChangeLaurentHom n R F ∈ RelativeWeylInvariant.weylInvariantSubalgebra (n / 2) R := by
  rw [RelativeWeylInvariant.weylInvariantSubalgebra_eq_inf, Algebra.mem_inf]
  exact ⟨fun ε ↦ by rw [weylAlgEquiv_ofSigns_baseChangeLaurentHom, hF (liftSignsPerm n ε)],
    fun σ ↦ by rw [weylAlgEquiv_ofPerm_baseChangeLaurentHom, hF (liftBlockPerm n σ)]⟩

/-- **Unramified $L$-Group Base Change Algebra Homomorphism**
$b_{E_v / F_v} : \mathcal{L}_n(R)^{S_n} \to \mathcal{L}_r(R)^{W_0(r)}$
(Cartier 1979 §3.9, Goldberg 1994 §2). -/
noncomputable def unramifiedBaseChangeHom (n : ℕ) (R : Type*) [CommRing R] :
    RelativeWeylInvariant.permInvariantSubalgebra n R →ₐ[R]
      RelativeWeylInvariant.weylInvariantSubalgebra (n / 2) R :=
  ((baseChangeLaurentHom n R).comp
    (RelativeWeylInvariant.permInvariantSubalgebra n R).val).codRestrict
    (RelativeWeylInvariant.weylInvariantSubalgebra (n / 2) R)
    fun F ↦ baseChangeLaurentHom_mem_weylInvariant_of_mem_permInvariant n R F.2

/-- Underlying `TorusLaurent (n / 2) R` value of `unramifiedBaseChangeHom n R F`. -/
@[simp]
theorem coe_unramifiedBaseChangeHom (n : ℕ) (R : Type*) [CommRing R]
    (F : RelativeWeylInvariant.permInvariantSubalgebra n R) :
    (unramifiedBaseChangeHom n R F).val = baseChangeLaurentHom n R F.val := rfl

/-- Chevalley-polynomial form of the unramified base-change algebra homomorphism. -/
noncomputable def unramifiedBaseChangePolyHom (n : ℕ) (R : Type*) [CommRing R] :
    RelativeWeylInvariant.permInvariantSubalgebra n R →ₐ[R] MvPolynomial (Fin (n / 2)) R :=
  (RelativeWeylInvariant.chevalleySatakeEquiv (n / 2) R).symm.toAlgHom.comp
    (unramifiedBaseChangeHom n R)

/-- Spherical Hecke base-change algebra homomorphism
$\mathcal{L}_n(R)^{S_n} \to \mathcal{H}_R(G, K)$ obtained via `cartierSatakeWeylEquiv`. -/
noncomputable def sphericalHeckeBaseChangeHom {G : Type*} [Group G] {K M N : Subgroup G}
    {R : Type*} [CommRing R] [(ConstantTermHom.leviCompact K M).Normal]
    (hnorm : ∀ m ∈ M, ∀ u ∈ N, m * u * m⁻¹ ∈ N)
    (hdecomp : ∀ g : G, ∃ m ∈ M, ∃ u ∈ N, ∃ k ∈ K, g = m * u * k)
    (hinter : ∀ ⦃m : G⦄, m ∈ M → ∀ ⦃u : G⦄, u ∈ N → m * u ∈ K → m ∈ K) (n : ℕ) (q : Rˣ)
    (e_M : M ⧸ ConstantTermHom.leviCompact K M ≃* Multiplicative (Fin (n / 2) → ℤ))
    (T : Module.Basis (DominantSatakeBasis.DomCochar (n / 2)) R
      (SphericalHeckeAlgebra.SphericalHecke G K R))
    (hW : ∀ μ, SatakeMasterBridge.unitaryTorusSatakeHom hnorm hdecomp hinter n q e_M (T μ) ∈
      RelativeWeylInvariant.weylInvariantSubalgebra (n / 2) R)
    (htri : DominantSatakeBasis.IsSatakeTriangular n q
      (fun μ ↦ SatakeMasterBridge.weylInvariantBridgeEquiv (n / 2) R
        ⟨SatakeMasterBridge.unitaryTorusSatakeHom hnorm hdecomp hinter n q e_M (T μ), hW μ⟩)) :
    RelativeWeylInvariant.permInvariantSubalgebra n R →ₐ[R]
      SphericalHeckeAlgebra.SphericalHecke G K R :=
  (cartierSatakeWeylEquiv hnorm hdecomp hinter n q e_M T hW htri).symm.toAlgHom.comp
    (unramifiedBaseChangeHom n R)

/-- Unconditional spherical Hecke base-change homomorphism onto the canonical `WeylTorusGroup`
model. -/
noncomputable def canonicalSphericalHeckeBaseChangeHom (n : ℕ) (R : Type*) [CommRing R] :
    RelativeWeylInvariant.permInvariantSubalgebra n R →ₐ[R]
      SphericalHeckeAlgebra.SphericalHecke
        (SatakeMasterBridge.WeylTorusGroup (n / 2))
        (SatakeMasterBridge.weylTorusCompact (n / 2)) R :=
  (SatakeMasterBridge.canonicalUnitarySatakeWeylEquiv n R).symm.toAlgHom.comp
    (unramifiedBaseChangeHom n R)

/-! #### 2.1 Unramified Character Compatibility and ${}^L U_n(C)$ Twisted-Conjugacy Invariance -/

/-- Evaluating `baseChangeLaurentHom n R` at `α : Fin (n / 2) → Cˣ` coincides with evaluating at
`SatakeBaseChange.satakeBaseChangeDiag n α`. -/
theorem evalTorusLaurent_comp_baseChangeLaurentHom (n : ℕ) {R C : Type*}
    [CommRing R] [CommRing C] [Algebra R C] (α : Fin (n / 2) → Cˣ) :
    (RelativeWeylInvariant.evalTorusLaurent (R := R) α).comp (baseChangeLaurentHom n R) =
      RelativeWeylInvariant.evalTorusLaurent (R := R) (SatakeBaseChange.satakeBaseChangeDiag n α) :=
  RelativeWeylInvariant.evalTorusLaurent_unique fun i ↦ by
    rw [AlgHom.comp_apply]
    by_cases h1 : (i : ℕ) < n / 2
    · let k : Fin (n / 2) := ⟨i.val, h1⟩
      have hi_eq : i = Fin.castLE (Nat.div_le_self n 2) k := rfl
      rw [hi_eq, baseChangeLaurentHom_coordX_castLE, RelativeWeylInvariant.evalTorusLaurent_coordX,
        SatakeBaseChange.satakeBaseChangeDiag_castLE]
    · by_cases h2 : (Fin.rev i : ℕ) < n / 2
      · let k : Fin (n / 2) := ⟨(Fin.rev i).val, h2⟩
        have hi_eq : i = Fin.rev (Fin.castLE (Nat.div_le_self n 2) k) := (Fin.rev_rev i).symm
        rw [hi_eq, baseChangeLaurentHom_coordX_rev_castLE,
          RelativeWeylInvariant.evalTorusLaurent_coordXInv,
          SatakeBaseChange.satakeBaseChangeDiag_rev_castLE]
      · have hc1 : baseChangeLaurentHom n R (RelativeWeylInvariant.coordX (R := R) i) = 1 := by
          rw [baseChangeLaurentHom, RelativeWeylInvariant.evalTorusLaurent_coordX]
          simp only [baseChangeLaurentUnits, h1, h2, ↓reduceDIte, Units.val_one]
        have hrev_eq : Fin.rev i = i := by
          ext
          rw [Fin.val_rev] at h2 ⊢
          have hi_lt := i.isLt
          omega
        have hdiag1 : SatakeBaseChange.satakeBaseChangeDiag n α i = 1 := by
          change SatakeBaseChange.satakeCosectionDiag n α i *
            (SatakeBaseChange.satakeCosectionDiag n α (Fin.rev i))⁻¹ = 1
          rw [hrev_eq, mul_inv_cancel]
        rw [hc1, map_one, hdiag1, Units.val_one]

/-- **Unramified Spherical Character Compatibility**: evaluating `unramifiedBaseChangeHom n C F`
at `α : Fin (n / 2) → Cˣ` equals evaluating $F$ at `SatakeBaseChange.satakeBaseChangeDiag n α`. -/
theorem eval_unramifiedBaseChangeHom_eq_satakeBaseChangeDiag (n : ℕ) {C : Type*} [CommRing C]
    (α : Fin (n / 2) → Cˣ) (F : RelativeWeylInvariant.permInvariantSubalgebra n C) :
    RelativeWeylInvariant.evalTorusLaurent (R := C) α (unramifiedBaseChangeHom n C F).val =
      RelativeWeylInvariant.evalTorusLaurent (R := C)
        (SatakeBaseChange.satakeBaseChangeDiag n α) F.val :=
  AlgHom.congr_fun (evalTorusLaurent_comp_baseChangeLaurentHom n (R := C) α) F.val

private lemma coeff_finset_sum {ι B : Type*} [Semiring B] (s : Finset ι)
    (g : ι → Polynomial B) (m : ℕ) :
    (∑ x ∈ s, g x).coeff m = ∑ x ∈ s, (g x).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hni ih => rw [Finset.sum_insert hni, Finset.sum_insert hni, Polynomial.coeff_add, ih]

/-- Generating-polynomial identity: the $X^m$-coefficient of $\prod_{i=0}^{n-1} (1 + C(f_i) X)$
equals $\mathrm{aeval}\,f\,(e_m)$. -/
theorem coeff_prod_one_add_C_mul_X_eq_aeval_esymm {n : ℕ} {R A : Type*}
    [CommRing R] [CommRing A] [Algebra R A] (f : Fin n → A) (m : ℕ) :
    (∏ i : Fin n, (1 + Polynomial.C (f i) * Polynomial.X)).coeff m =
      MvPolynomial.aeval f (MvPolynomial.esymm (Fin n) R m) := by
  have hswap : (∏ i : Fin n, (1 + Polynomial.C (f i) * Polynomial.X)) =
      ∏ i ∈ (Finset.univ : Finset (Fin n)), (Polynomial.C (f i) * Polynomial.X + 1) :=
    Finset.prod_congr rfl fun _ _ ↦ add_comm _ _
  rw [hswap, Finset.prod_add]
  have hterm : ∀ t ∈ (Finset.univ : Finset (Fin n)).powerset,
      (∏ i ∈ t, Polynomial.C (f i) * Polynomial.X) * (∏ _ ∈ Finset.univ \ t, (1 : Polynomial A)) =
        Polynomial.C (∏ i ∈ t, f i) * Polynomial.X ^ t.card := fun t _ ↦ by
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const,
      ← map_prod Polynomial.C]
  rw [Finset.sum_congr rfl hterm, coeff_finset_sum]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have hfilt : (Finset.univ : Finset (Fin n)).powerset.filter (fun t ↦ m = t.card) =
      (Finset.univ : Finset (Fin n)).powersetCard m := by
    ext t
    simp [Finset.powersetCard_eq_filter, eq_comm]
  rw [hfilt, MvPolynomial.aeval_esymm_eq_multiset_esymm, Finset.esymm_map_val]

private noncomputable def laurentNonnegToMvPoly (n : ℕ) (C : Type*) [CommRing C] :
    RelativeWeylInvariant.TorusLaurent n C →+ MvPolynomial (Fin n) C :=
  MonoidAlgebra.liftNC (MvPolynomial.C : C →+* MvPolynomial (Fin n) C).toAddMonoidHom fun m ↦
    MvPolynomial.monomial
      (Finsupp.equivFunOnFinite.symm fun i ↦ (Multiplicative.toAdd m i).natAbs) 1

private lemma evalTorusLaurent_eq_of_revCharpoly_diagonal_eq (n : ℕ) {C : Type*} [CommRing C]
    {u v : Fin n → Cˣ}
    (hrev : SatakeBaseChange.revCharpoly (Matrix.diagonal (fun i ↦ (u i : C))) =
      SatakeBaseChange.revCharpoly (Matrix.diagonal (fun i ↦ (v i : C))))
    (F : RelativeWeylInvariant.permInvariantSubalgebra n C) :
    RelativeWeylInvariant.evalTorusLaurent (R := C) u F.val =
      RelativeWeylInvariant.evalTorusLaurent (R := C) v F.val := by
  rw [SatakeBaseChange.revCharpoly_diagonal, SatakeBaseChange.revCharpoly_diagonal] at hrev
  let negX : Polynomial C →+* Polynomial C := Polynomial.eval₂RingHom Polynomial.C (-Polynomial.X)
  have hpos : (∏ i : Fin n, (1 + Polynomial.C (u i : C) * Polynomial.X)) =
      ∏ i : Fin n, (1 + Polynomial.C (v i : C) * Polynomial.X) := by
    have hmap := congrArg negX hrev
    have hfac : ∀ w : Fin n → Cˣ,
        negX (∏ i : Fin n, (1 - Polynomial.C (w i : C) * Polynomial.X)) =
          ∏ i : Fin n, (1 + Polynomial.C (w i : C) * Polynomial.X) := fun w ↦ by
      rw [map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [map_sub, map_one, map_mul]
      simp only [negX, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, Polynomial.eval₂_X,
        mul_neg, sub_neg_eq_add]
    rwa [hfac u, hfac v] at hmap
  have hesymm : ∀ m : ℕ,
      MvPolynomial.aeval (fun i ↦ (u i : C)) (MvPolynomial.esymm (Fin n) C m) =
        MvPolynomial.aeval (fun i ↦ (v i : C)) (MvPolynomial.esymm (Fin n) C m) := fun m ↦ by
    rw [← coeff_prod_one_add_C_mul_X_eq_aeval_esymm, ← coeff_prod_one_add_C_mul_X_eq_aeval_esymm,
      hpos]
  have hsymm_poly : ∀ P : MvPolynomial (Fin n) C, P.IsSymmetric →
      MvPolynomial.aeval (fun i ↦ (u i : C)) P = MvPolynomial.aeval (fun i ↦ (v i : C)) P := by
    intro P hP
    let Q := (MvPolynomial.esymmAlgEquiv (Fin n) C (Fintype.card_fin n)).symm ⟨P, hP⟩
    have hPQ : (MvPolynomial.esymmAlgEquiv (Fin n) C (Fintype.card_fin n) Q).1 = P :=
      congrArg Subtype.val
        (AlgEquiv.apply_symm_apply (MvPolynomial.esymmAlgEquiv (Fin n) C (Fintype.card_fin n))
          ⟨P, hP⟩)
    rw [← hPQ]
    change ((MvPolynomial.aeval (fun i ↦ (u i : C))).comp
        ((MvPolynomial.symmetricSubalgebra (Fin n) C).val.comp
          (MvPolynomial.esymmAlgEquiv (Fin n) C (Fintype.card_fin n)).toAlgHom)) Q =
      ((MvPolynomial.aeval (fun i ↦ (v i : C))).comp
        ((MvPolynomial.symmetricSubalgebra (Fin n) C).val.comp
          (MvPolynomial.esymmAlgEquiv (Fin n) C (Fintype.card_fin n)).toAlgHom)) Q
    refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun j ↦ ?_) Q
    change MvPolynomial.aeval (fun i ↦ (u i : C))
        ((MvPolynomial.esymmAlgEquiv (Fin n) C (Fintype.card_fin n) (MvPolynomial.X j)).1) =
      MvPolynomial.aeval (fun i ↦ (v i : C))
        ((MvPolynomial.esymmAlgEquiv (Fin n) C (Fintype.card_fin n) (MvPolynomial.X j)).1)
    have hej : ((MvPolynomial.esymmAlgEquiv (Fin n) C (Fintype.card_fin n))
        (MvPolynomial.X j)).1 = MvPolynomial.esymm (Fin n) C (j.val + 1) := by
      change (MvPolynomial.esymmAlgHom (Fin n) C n (MvPolynomial.X j)).1 = _
      rw [MvPolynomial.esymmAlgHom_apply, MvPolynomial.aeval_X]
    rw [hej, hesymm (j.val + 1)]
  have hprod_eq : (∏ i : Fin n, u i : Cˣ) = ∏ i : Fin n, v i := by
    apply Units.ext
    change Units.coeHom C (∏ i : Fin n, u i) = Units.coeHom C (∏ i : Fin n, v i)
    rw [map_prod, map_prod]
    change (∏ i : Fin n, (u i : C)) = ∏ i : Fin n, (v i : C)
    have htop : ∀ w : Fin n → Cˣ,
        MvPolynomial.aeval (fun i ↦ (w i : C)) (MvPolynomial.esymm (Fin n) C n) =
          ∏ i : Fin n, (w i : C) := fun w ↦ by
      rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, Finset.esymm_map_val]
      have hcard : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
        simpa using Finset.powersetCard_self (Finset.univ : Finset (Fin n))
      rw [hcard, Finset.sum_singleton]
    rw [← htop u, ← htop v, hesymm n]
  let rowSup : Multiplicative (Fin n → ℤ) → ℕ :=
    fun m ↦ Finset.univ.sup fun i : Fin n ↦ (Multiplicative.toAdd m i).natAbs
  let N : ℕ := F.val.coeff.support.sup rowSup
  let constN : Fin n → ℤ := fun _ ↦ (N : ℤ)
  let G : RelativeWeylInvariant.TorusLaurent n C :=
    RelativeWeylInvariant.laurentBasis C constN * F.val
  have hG_nonneg : ∀ m ∈ G.coeff.support, ∀ i : Fin n, 0 ≤ Multiplicative.toAdd m i := by
    intro m hm i
    rw [Finsupp.mem_support_iff] at hm
    have hcoeff_shift : G.coeff m =
        F.val.coeff (Multiplicative.ofAdd (Multiplicative.toAdd m - constN)) := by
      change (MonoidAlgebra.single (Multiplicative.ofAdd constN) (1 : C) * F.val).coeff m = _
      have hm_split : m = Multiplicative.ofAdd constN *
          Multiplicative.ofAdd (Multiplicative.toAdd m - constN) := by
        rw [← ofAdd_add, add_sub_cancel, ofAdd_toAdd]
      conv_lhs => rw [hm_split]
      induction F.val using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb =>
        rw [mul_add, MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add,
          Finsupp.add_apply, Finsupp.add_apply, ha, hb]
      | single m' c =>
        rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.coeff_single,
          MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
        simp only [mul_left_cancel_iff]
    rw [hcoeff_shift] at hm
    have hsupp := Finsupp.mem_support_iff.mpr hm
    have hb1 : (Multiplicative.toAdd m i - (N : ℤ)).natAbs ≤
        rowSup (Multiplicative.ofAdd (Multiplicative.toAdd m - constN)) :=
      Finset.le_sup (f := fun j : Fin n ↦ (Multiplicative.toAdd m j - (N : ℤ)).natAbs)
        (Finset.mem_univ i)
    have hb2 : rowSup (Multiplicative.ofAdd (Multiplicative.toAdd m - constN)) ≤ N :=
      Finset.le_sup (f := rowSup) hsupp
    have hb := le_trans hb1 hb2
    omega
  have hG_perm : G ∈ RelativeWeylInvariant.permInvariantSubalgebra n C :=
    (RelativeWeylInvariant.permInvariantSubalgebra n C).mul_mem
      (fun σ ↦ by
        rw [RelativeWeylInvariant.weylAlgEquiv_laurentBasis]
        congr 1) F.2
  have hret_single : ∀ (m : Multiplicative (Fin n → ℤ)) (c : C),
      laurentNonnegToMvPoly n C (MonoidAlgebra.single m c) =
        MvPolynomial.monomial
          (Finsupp.equivFunOnFinite.symm fun i ↦ (Multiplicative.toAdd m i).natAbs) c :=
    fun m c ↦ by
      rw [laurentNonnegToMvPoly, MonoidAlgebra.liftNC_single]
      change MvPolynomial.C c * MvPolynomial.monomial _ 1 = _
      rw [MvPolynomial.C_mul_monomial, mul_one]
  have hP_symm : (laurentNonnegToMvPoly n C G).IsSymmetric := fun σ ↦ by
    have hren : ∀ H : RelativeWeylInvariant.TorusLaurent n C,
        MvPolynomial.rename σ (laurentNonnegToMvPoly n C H) =
          laurentNonnegToMvPoly n C
            (RelativeWeylInvariant.weylAlgEquiv (RelativeWeylInvariant.ofPerm σ) H) := fun H ↦ by
      induction H using MonoidAlgebra.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | single m c =>
        have hdom : RelativeWeylInvariant.weylAlgEquiv (RelativeWeylInvariant.ofPerm σ)
            (MonoidAlgebra.single m c) =
            MonoidAlgebra.single
              (Multiplicative.ofAdd (RelativeWeylInvariant.ofPerm σ • Multiplicative.toAdd m)) c :=
          MonoidAlgebra.domCongr_single _ _ _
        rw [hret_single, hdom, hret_single, MvPolynomial.rename_monomial]
        refine congrArg (fun d ↦ MvPolynomial.monomial d c) ?_
        ext i
        rw [Finsupp.mapDomain_equiv_apply]
        rfl
    rw [hren G, hG_perm σ]
  have heval_G : ∀ w : Fin n → Cˣ,
      RelativeWeylInvariant.evalTorusLaurent (R := C) w G =
        MvPolynomial.aeval (fun i ↦ (w i : C)) (laurentNonnegToMvPoly n C G) := fun w ↦ by
    conv_lhs => rw [← MonoidAlgebra.sum_coeff_single G]
    conv_rhs => rw [← MonoidAlgebra.sum_coeff_single G]
    rw [Finsupp.sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hsm : MonoidAlgebra.single m (G.coeff m) =
        G.coeff m • RelativeWeylInvariant.laurentBasis C (Multiplicative.toAdd m) := by
      change MonoidAlgebra.single m (G.coeff m) =
        G.coeff m • MonoidAlgebra.single (Multiplicative.ofAdd (Multiplicative.toAdd m)) 1
      rw [ofAdd_toAdd, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [hret_single, MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, smul_eq_mul, hsm, AlgHom.map_smul_of_tower,
      RelativeWeylInvariant.evalTorusLaurent_laurentBasis, smul_eq_mul]
    congr 1
    let d : Fin n →₀ ℕ :=
      Finsupp.equivFunOnFinite.symm fun i ↦ (Multiplicative.toAdd m i).natAbs
    change (∏ i : Fin n, (((w i ^ Multiplicative.toAdd m i : Cˣ)) : C)) =
      ∏ i ∈ d.support, (w i : C) ^ d i
    symm
    refine (Finset.prod_subset d.support.subset_univ fun i _ hi ↦ ?_).trans
      (Finset.prod_congr rfl fun i _ ↦ ?_)
    · rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
    · have hnn : ((d i : ℕ) : ℤ) = Multiplicative.toAdd m i :=
        Int.natAbs_of_nonneg (hG_nonneg m hm i)
      rw [← hnn, zpow_natCast, Units.val_pow_eq_pow_val]
  have hN_fac : ∀ w : Fin n → Cˣ,
      RelativeWeylInvariant.evalTorusLaurent (R := C) w
        (RelativeWeylInvariant.laurentBasis C constN) =
        ((((∏ i : Fin n, w i) ^ N : Cˣ) : C)) := fun w ↦ by
    rw [RelativeWeylInvariant.evalTorusLaurent_laurentBasis, Units.val_pow_eq_pow_val]
    have hcoe : (((∏ i : Fin n, w i : Cˣ) : C)) = ∏ i : Fin n, (w i : C) :=
      map_prod (Units.coeHom C) w Finset.univ
    rw [hcoe, ← Finset.prod_pow]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [zpow_natCast, Units.val_pow_eq_pow_val]
  have hGu := heval_G u
  have hGv := heval_G v
  rw [map_mul, hN_fac u] at hGu
  rw [map_mul, hN_fac v, ← hprod_eq] at hGv
  have hmul_eq := hGu.trans ((hsymm_poly _ hP_symm).trans hGv.symm)
  let U : Cˣ := (∏ i : Fin n, u i) ^ N
  calc
    RelativeWeylInvariant.evalTorusLaurent (R := C) u F.val
        = ((U⁻¹ : Cˣ) : C) * ((U : C) *
            RelativeWeylInvariant.evalTorusLaurent (R := C) u F.val) := by
          rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    _ = ((U⁻¹ : Cˣ) : C) * ((U : C) *
            RelativeWeylInvariant.evalTorusLaurent (R := C) v F.val) := by rw [hmul_eq]
    _ = RelativeWeylInvariant.evalTorusLaurent (R := C) v F.val := by
          rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]

/-- **$\theta_n$-Twisted Conjugacy Invariance of Unramified Base-Change Characters**: if
`satakeCosection n α` and `satakeCosection n β` are $\theta_n$-twisted conjugate in
$\mathrm{GL}_n(C)$, then every $F \in \mathrm{permInvariantSubalgebra}\,n\,C$ evaluates identically
after base change at $\alpha$ and $\beta$. -/
theorem eval_unramifiedBaseChangeHom_eq_of_isTwistedConj (n : ℕ) {C : Type*} [CommRing C]
    {α β : Fin (n / 2) → Cˣ}
    (htw : LanglandsDualTransfer.IsTwistedConj
      (SatakeBaseChange.satakeCosection n α) (SatakeBaseChange.satakeCosection n β))
    (F : RelativeWeylInvariant.permInvariantSubalgebra n C) :
    RelativeWeylInvariant.evalTorusLaurent (R := C) α (unramifiedBaseChangeHom n C F).val =
      RelativeWeylInvariant.evalTorusLaurent (R := C) β (unramifiedBaseChangeHom n C F).val := by
  rw [eval_unramifiedBaseChangeHom_eq_satakeBaseChangeDiag,
    eval_unramifiedBaseChangeHom_eq_satakeBaseChangeDiag]
  have hrev := (SatakeBaseChange.revCharpoly_baseChangeGL_eq_of_isTwistedConj htw).symm
  rw [SatakeBaseChange.val_baseChangeGL_satakeCosection,
    SatakeBaseChange.val_baseChangeGL_satakeCosection] at hrev
  exact evalTorusLaurent_eq_of_revCharpoly_diagonal_eq n hrev F

/-- **${}^L U_n(C)$ Frobenius-Coset Conjugacy Invariance**: if `(satakeCosection n α, 1)` and
`(satakeCosection n β, 1)` are $\mathrm{GL}_n(C)$-conjugate in `UnitaryLGroup n C`, then
`unramifiedBaseChangeHom n C F` takes equal values at `α` and `β`. -/
theorem eval_unramifiedBaseChangeHom_eq_of_lgroup_conj (n : ℕ) {C : Type*} [CommRing C]
    {α β : Fin (n / 2) → Cˣ}
    (hconj : ∃ h : Matrix.GeneralLinearGroup (Fin n) C,
      LanglandsDualTransfer.inlGL n C h *
          (⟨SatakeBaseChange.satakeCosection n α, 1⟩ : LanglandsDualTransfer.UnitaryLGroup n C) *
          (LanglandsDualTransfer.inlGL n C h)⁻¹ =
        ⟨SatakeBaseChange.satakeCosection n β, 1⟩)
    (F : RelativeWeylInvariant.permInvariantSubalgebra n C) :
    (⟨SatakeBaseChange.satakeCosection n α, 1⟩ : LanglandsDualTransfer.UnitaryLGroup n C) ^ 2 =
        LanglandsDualTransfer.inlGL n C
          (LanglandsDualTransfer.baseChangeGL (SatakeBaseChange.satakeCosection n α)) ∧
      RelativeWeylInvariant.evalTorusLaurent (R := C) α (unramifiedBaseChangeHom n C F).val =
        RelativeWeylInvariant.evalTorusLaurent (R := C) β (unramifiedBaseChangeHom n C F).val :=
  ⟨LanglandsDualTransfer.frob_one_sq _,
    eval_unramifiedBaseChangeHom_eq_of_isTwistedConj n
      ((LanglandsDualTransfer.exists_conj_inlGL_frob_one_iff_isTwistedConj _ _).mp hconj) F⟩

/-! #### 2.2 Surjectivity of `unramifiedBaseChangeHom n R` for All $n$ and All Commutative Rings -/

/-- $m$-th elementary symmetric polynomial $E_m(Z_0, \dots, Z_{n-1})$ bundled in
`permInvariantSubalgebra n R`. -/
noncomputable def glEsymmElem (n : ℕ) (R : Type*) [CommRing R] (m : ℕ) :
    RelativeWeylInvariant.permInvariantSubalgebra n R :=
  ⟨MvPolynomial.aeval (R := R) (RelativeWeylInvariant.coordX (R := R))
      (MvPolynomial.esymm (Fin n) R m), fun σ ↦ by
    have hhom : (RelativeWeylInvariant.weylAlgEquiv (R := R)
        (RelativeWeylInvariant.ofPerm σ)).toAlgHom.comp
        (MvPolynomial.aeval (R := R) (RelativeWeylInvariant.coordX (R := R))) =
        (MvPolynomial.aeval (R := R) (RelativeWeylInvariant.coordX (R := R))).comp
          (MvPolynomial.rename σ) := MvPolynomial.algHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.rename_X]
      change RelativeWeylInvariant.weylAlgEquiv _
        (RelativeWeylInvariant.laurentBasis R (RelativeWeylInvariant.basisCochar i)) = _
      rw [RelativeWeylInvariant.weylAlgEquiv_laurentBasis,
        RelativeWeylInvariant.ofPerm_smul_basisCochar]
      rfl
    exact (AlgHom.congr_fun hhom _).trans
      (congrArg (MvPolynomial.aeval (R := R) (RelativeWeylInvariant.coordX (R := R)))
        (MvPolynomial.esymm_isSymmetric (Fin n) R m σ))⟩

private lemma quad_prod_eq_sum_esymm_symmCoord (r : ℕ) (R : Type*) [CommRing R] :
    (∏ k : Fin r,
      ((1 + Polynomial.X ^ 2 : Polynomial (RelativeWeylInvariant.TorusLaurent r R)) +
        Polynomial.C (RelativeWeylInvariant.symmCoord k) * Polynomial.X)) =
      ∑ j ∈ Finset.range (r + 1),
        Polynomial.C (MvPolynomial.aeval RelativeWeylInvariant.symmCoord
          (MvPolynomial.esymm (Fin r) R j)) *
          (Polynomial.X ^ j * (1 + Polynomial.X ^ 2) ^ (r - j)) := by
  have hcomm : (∏ k : Fin r,
      ((1 + Polynomial.X ^ 2 : Polynomial (RelativeWeylInvariant.TorusLaurent r R)) +
        Polynomial.C (RelativeWeylInvariant.symmCoord k) * Polynomial.X)) =
      ∏ k ∈ (Finset.univ : Finset (Fin r)),
        (Polynomial.C (RelativeWeylInvariant.symmCoord k) * Polynomial.X +
          (1 + Polynomial.X ^ 2)) :=
    Finset.prod_congr rfl fun _ _ ↦ add_comm _ _
  rw [hcomm, Finset.prod_add, Finset.sum_powerset]
  have hcard_univ : (Finset.univ : Finset (Fin r)).card = r := Finset.card_fin r
  rw [hcard_univ]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner : ∀ t ∈ (Finset.univ : Finset (Fin r)).powersetCard j,
      (∏ k ∈ t, Polynomial.C (RelativeWeylInvariant.symmCoord k :
          RelativeWeylInvariant.TorusLaurent r R) * Polynomial.X) *
        (∏ _ ∈ Finset.univ \ t, (1 + Polynomial.X ^ 2)) =
        Polynomial.C (∏ k ∈ t, (RelativeWeylInvariant.symmCoord k :
          RelativeWeylInvariant.TorusLaurent r R)) *
          (Polynomial.X ^ j * (1 + Polynomial.X ^ 2) ^ (r - j)) := fun t ht ↦ by
    have ht_card : t.card = j := (Finset.mem_powersetCard.mp ht).2
    have hsdiff : (Finset.univ \ t).card = r - j := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ t), hcard_univ, ht_card]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, ht_card, hsdiff,
      ← map_prod Polynomial.C, mul_assoc]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← map_sum Polynomial.C,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, Finset.esymm_map_val]

/-- **Surjectivity of Unramified $L$-Group Base Change (`unramifiedBaseChangeHom_surjective`)**:
for every dimension $n \in \mathbb{N}$ and every commutative ring $R$,
`unramifiedBaseChangeHom n R` is surjective. -/
theorem unramifiedBaseChangeHom_surjective (n : ℕ) (R : Type*) [CommRing R] :
    Function.Surjective (unramifiedBaseChangeHom n R) := by
  let r := n / 2
  let J : Subalgebra R (RelativeWeylInvariant.TorusLaurent r R) :=
    ((baseChangeLaurentHom n R).comp
      (RelativeWeylInvariant.permInvariantSubalgebra n R).val).range
  let Q : Polynomial (RelativeWeylInvariant.TorusLaurent r R) :=
    ∏ i : Fin n, (1 + Polynomial.C (baseChangeLaurentHom n R
      (RelativeWeylInvariant.coordX (R := R) i)) * Polynomial.X)
  have hQ_coeff_mem : ∀ d : ℕ, Q.coeff d ∈ J := fun d ↦ by
    rw [coeff_prod_one_add_C_mul_X_eq_aeval_esymm (R := R)]
    refine ⟨glEsymmElem n R d, ?_⟩
    have hcomp : (baseChangeLaurentHom n R).comp
        (MvPolynomial.aeval (R := R) (RelativeWeylInvariant.coordX (R := R))) =
        MvPolynomial.aeval (R := R) (fun i ↦ baseChangeLaurentHom n R
          (RelativeWeylInvariant.coordX (R := R) i)) :=
      MvPolynomial.algHom_ext fun _ ↦ by simp
    exact AlgHom.congr_fun hcomp (MvPolynomial.esymm (Fin n) R d)
  let P_quad : Polynomial (RelativeWeylInvariant.TorusLaurent r R) :=
    ∏ k : Fin r, ((1 + Polynomial.X ^ 2) +
      Polynomial.C (RelativeWeylInvariant.symmCoord k) * Polynomial.X)
  have hQ_split : Q = (∏ i ∈ midFinset n, (1 + Polynomial.X)) * P_quad := by
    dsimp only [Q, P_quad]
    rw [prod_fin_pair_rev]
    congr 1
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
      have hmid1 : baseChangeLaurentHom n R (RelativeWeylInvariant.coordX (R := R) i) = 1 := by
        rw [baseChangeLaurentHom, RelativeWeylInvariant.evalTorusLaurent_coordX]
        simp only [baseChangeLaurentUnits, h1, h2, ↓reduceDIte, Units.val_one]
      rw [hmid1, Polynomial.C_1, one_mul]
    · refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [baseChangeLaurentHom_coordX_castLE, baseChangeLaurentHom_coordX_rev_castLE]
      have hmul1 : Polynomial.C (RelativeWeylInvariant.coordX k :
          RelativeWeylInvariant.TorusLaurent r R) *
          Polynomial.C (RelativeWeylInvariant.coordXInv k) = 1 := by
        rw [← Polynomial.C_mul, RelativeWeylInvariant.coordX_mul_coordXInv, Polynomial.C_1]
      have hadd : Polynomial.C (RelativeWeylInvariant.symmCoord k :
          RelativeWeylInvariant.TorusLaurent r R) =
          Polynomial.C (RelativeWeylInvariant.coordX k) +
            Polynomial.C (RelativeWeylInvariant.coordXInv k) := map_add Polynomial.C _ _
      rw [hadd]
      calc
        (1 + Polynomial.C (RelativeWeylInvariant.coordX k) * Polynomial.X) *
            (1 + Polynomial.C (RelativeWeylInvariant.coordXInv k) * Polynomial.X)
            = 1 + (Polynomial.C (RelativeWeylInvariant.coordX k) +
                Polynomial.C (RelativeWeylInvariant.coordXInv k)) * Polynomial.X +
                (Polynomial.C (RelativeWeylInvariant.coordX k) *
                  Polynomial.C (RelativeWeylInvariant.coordXInv k)) * Polynomial.X ^ 2 := by ring
        _ = (1 + Polynomial.X ^ 2) +
              (Polynomial.C (RelativeWeylInvariant.coordX k) +
                Polynomial.C (RelativeWeylInvariant.coordXInv k)) * Polynomial.X := by
              rw [hmul1, one_mul]
              ring
  have hP_coeff_mem : ∀ d : ℕ, P_quad.coeff d ∈ J := by
    by_cases hpar : n % 2 = 0
    · have hempty : midFinset n = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
        rcases (Finset.mem_filter.mp hi).2 with ⟨h1, h2⟩
        have hi_lt := i.isLt
        rw [Fin.val_rev] at h2
        omega
      intro d
      have hQP : Q = P_quad := by rw [hQ_split, hempty, Finset.prod_empty, one_mul]
      rw [← hQP]
      exact hQ_coeff_mem d
    · have hsing : midFinset n = {⟨n / 2, by omega⟩} := by
        ext i
        simp only [midFinset, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton, Fin.ext_iff, Fin.val_rev]
        have hi_lt := i.isLt
        omega
      have hQP : Q = (1 + Polynomial.X) * P_quad := by rw [hQ_split, hsing, Finset.prod_singleton]
      intro d
      induction d with
      | zero =>
        have hc0 : Q.coeff 0 = P_quad.coeff 0 := by
          rw [hQP, add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero, add_zero]
        rw [← hc0]
        exact hQ_coeff_mem 0
      | succ m ih =>
        have hcm : P_quad.coeff (m + 1) + P_quad.coeff m = Q.coeff (m + 1) := by
          rw [hQP, add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_X_mul]
        have hsub : P_quad.coeff (m + 1) = Q.coeff (m + 1) - P_quad.coeff m :=
          eq_sub_of_add_eq hcm
        rw [hsub]
        exact J.sub_mem (hQ_coeff_mem (m + 1)) ih
  have hesymm_Y_mem : ∀ m : ℕ, m ≤ r →
      MvPolynomial.aeval RelativeWeylInvariant.symmCoord (MvPolynomial.esymm (Fin r) R m) ∈ J := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm
      have hexp : P_quad.coeff m =
          ∑ j ∈ Finset.range (r + 1),
            MvPolynomial.aeval RelativeWeylInvariant.symmCoord (MvPolynomial.esymm (Fin r) R j) *
              ((Polynomial.X ^ j * (1 + Polynomial.X ^ 2) ^ (r - j) :
                Polynomial (RelativeWeylInvariant.TorusLaurent r R)).coeff m) := by
        dsimp only [P_quad]
        rw [quad_prod_eq_sum_esymm_symmCoord, coeff_finset_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Polynomial.coeff_C_mul _
      have habove : ∀ j : ℕ, m < j →
          ((Polynomial.X ^ j * (1 + Polynomial.X ^ 2) ^ (r - j) :
            Polynomial (RelativeWeylInvariant.TorusLaurent r R)).coeff m) = 0 := fun j hmj ↦ by
        rw [mul_comm, Polynomial.coeff_mul_X_pow']
        simp [not_le_of_gt hmj]
      have hdiag : ((Polynomial.X ^ m * (1 + Polynomial.X ^ 2) ^ (r - m) :
          Polynomial (RelativeWeylInvariant.TorusLaurent r R)).coeff m) = 1 := by
        rw [mul_comm, Polynomial.coeff_mul_X_pow']
        simp [Polynomial.coeff_zero_eq_eval_zero]
      have hscalar : ∀ j : ℕ,
          ((Polynomial.X ^ j * (1 + Polynomial.X ^ 2) ^ (r - j) :
            Polynomial (RelativeWeylInvariant.TorusLaurent r R)).coeff m) =
            algebraMap R (RelativeWeylInvariant.TorusLaurent r R)
              ((Polynomial.X ^ j * (1 + Polynomial.X ^ 2) ^ (r - j) : Polynomial R).coeff m) :=
        fun j ↦ by
          have hmap : Polynomial.map (algebraMap R (RelativeWeylInvariant.TorusLaurent r R))
              (Polynomial.X ^ j * (1 + Polynomial.X ^ 2) ^ (r - j)) =
              (Polynomial.X ^ j * (1 + Polynomial.X ^ 2) ^ (r - j) :
                Polynomial (RelativeWeylInvariant.TorusLaurent r R)) := by simp
          rw [← hmap, Polynomial.coeff_map]
      have hsplit : Finset.range (r + 1) =
          Finset.range m ∪ insert m (Finset.Ico (m + 1) (r + 1)) := by
        ext j
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_Ico]
        omega
      have hdisj1 : Disjoint (Finset.range m) (insert m (Finset.Ico (m + 1) (r + 1))) :=
        Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
          rw [Finset.mem_range] at hj1
          rw [Finset.mem_insert, Finset.mem_Ico] at hj2
          omega
      have hnotin : m ∉ Finset.Ico (m + 1) (r + 1) := by simp
      rw [hsplit, Finset.sum_union hdisj1, Finset.sum_insert hnotin] at hexp
      have htail_zero : (∑ j ∈ Finset.Ico (m + 1) (r + 1),
          MvPolynomial.aeval RelativeWeylInvariant.symmCoord (MvPolynomial.esymm (Fin r) R j) *
            ((Polynomial.X ^ j * (1 + Polynomial.X ^ 2) ^ (r - j) :
              Polynomial (RelativeWeylInvariant.TorusLaurent r R)).coeff m)) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by rw [habove j (Finset.mem_Ico.mp hj).1, mul_zero]
      rw [htail_zero, add_zero, hdiag, mul_one] at hexp
      let low := ∑ j ∈ Finset.range m,
        MvPolynomial.aeval RelativeWeylInvariant.symmCoord (MvPolynomial.esymm (Fin r) R j) *
          ((Polynomial.X ^ j * (1 + Polynomial.X ^ 2) ^ (r - j) :
            Polynomial (RelativeWeylInvariant.TorusLaurent r R)).coeff m)
      have hlow_mem : low ∈ J := J.sum_mem fun j hj ↦ by
        have hjm : j < m := Finset.mem_range.mp hj
        rw [hscalar j]
        exact J.mul_mem (ih j hjm (le_of_lt (lt_of_lt_of_le hjm hm))) (J.algebraMap_mem _)
      have hsub : MvPolynomial.aeval RelativeWeylInvariant.symmCoord
          (MvPolynomial.esymm (Fin r) R m) = P_quad.coeff m - low :=
        eq_sub_of_add_eq ((add_comm _ low).trans hexp.symm)
      rw [hsub]
      exact J.sub_mem (hP_coeff_mem m) hlow_mem
  intro w_elem
  let P_chev := (RelativeWeylInvariant.chevalleySatakeEquiv r R).symm w_elem
  have hchev_mem : ∀ Q : MvPolynomial (Fin r) R,
      (RelativeWeylInvariant.chevalleySatakeEquiv r R Q).1 ∈ J := fun Q ↦ by
    induction Q using MvPolynomial.induction_on with
    | C c =>
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
      exact J.algebraMap_mem c
    | add _ _ hp hq =>
      rw [map_add]
      exact J.add_mem hp hq
    | mul_X _ j hp =>
      rw [map_mul, Subalgebra.coe_mul, RelativeWeylInvariant.coe_chevalleySatakeEquiv_X]
      exact J.mul_mem hp (hesymm_Y_mem (j.val + 1) (Nat.succ_le_of_lt j.isLt))
  rcases hchev_mem P_chev with ⟨F, hF⟩
  refine ⟨F, Subtype.ext ?_⟩
  exact hF.trans (congrArg Subtype.val
    (AlgEquiv.apply_symm_apply (RelativeWeylInvariant.chevalleySatakeEquiv r R) w_elem))

/-- Surjectivity of `unramifiedBaseChangePolyHom n R` for all $n$ and all commutative rings $R$. -/
theorem unramifiedBaseChangePolyHom_surjective (n : ℕ) (R : Type*) [CommRing R] :
    Function.Surjective (unramifiedBaseChangePolyHom n R) :=
  (RelativeWeylInvariant.chevalleySatakeEquiv (n / 2) R).symm.surjective.comp
    (unramifiedBaseChangeHom_surjective n R)

/-! #### 2.3 Sharpness Theorems and Concrete Base-Change Witnesses -/

/-- Determinant character $Z_0 \cdots Z_{n-1}$ bundled inside `permInvariantSubalgebra n R`. -/
noncomputable def detLaurentElem (n : ℕ) (R : Type*) [CommRing R] :
    RelativeWeylInvariant.permInvariantSubalgebra n R :=
  ⟨RelativeWeylInvariant.laurentBasis R (fun _ : Fin n ↦ 1), fun σ ↦ by
    rw [RelativeWeylInvariant.weylAlgEquiv_laurentBasis]
    congr 1⟩

/-- Underlying `TorusLaurent n R` value of `detLaurentElem n R`. -/
@[simp]
theorem coe_detLaurentElem (n : ℕ) (R : Type*) [CommRing R] :
    (detLaurentElem n R).val = RelativeWeylInvariant.laurentBasis R (fun _ : Fin n ↦ 1) := rfl

/-- `unramifiedBaseChangeHom n R` annihilates `detLaurentElem n R - 1` in all dimensions $n$. -/
@[simp]
theorem unramifiedBaseChangeHom_det_sub_one_eq_zero (n : ℕ) (R : Type*) [CommRing R] :
    unramifiedBaseChangeHom n R (detLaurentElem n R - 1) = 0 := by
  apply Subtype.ext
  rw [map_sub, map_one, Subalgebra.coe_sub, Subalgebra.coe_one, coe_unramifiedBaseChangeHom]
  change baseChangeLaurentHom n R (RelativeWeylInvariant.laurentBasis R (fun _ : Fin n ↦ 1)) - 1 = 0
  rw [baseChangeLaurentHom_laurentBasis]
  have hd0 : dualBaseChangeCochar n (fun _ : Fin n ↦ (1 : ℤ)) = 0 := funext fun _ ↦ sub_self 1
  rw [hd0, RelativeWeylInvariant.laurentBasis_zero, sub_self]

/-- **Sharpness (Non-Injectivity of Unramified Base Change for $n \ge 2$)**: for every $m \in
\mathbb{N}$ and every nontrivial commutative ring $R$, `unramifiedBaseChangeHom (m + 2) R` is not
injective. -/
theorem not_injective_unramifiedBaseChangeHom (m : ℕ) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ Function.Injective (unramifiedBaseChangeHom (m + 2) R) := by
  intro hinj
  have hzero : unramifiedBaseChangeHom (m + 2) R (detLaurentElem (m + 2) R - 1) =
      unramifiedBaseChangeHom (m + 2) R 0 := by
    rw [unramifiedBaseChangeHom_det_sub_one_eq_zero, map_zero]
  have hc0 := congrArg (fun f : RelativeWeylInvariant.TorusLaurent (m + 2) R ↦
    f.coeff (Multiplicative.ofAdd (0 : Fin (m + 2) → ℤ))) (congrArg Subtype.val (hinj hzero))
  change (RelativeWeylInvariant.laurentBasis R (fun _ : Fin (m + 2) ↦ 1) -
      RelativeWeylInvariant.laurentBasis R (0 : Fin (m + 2) → ℤ)).coeff
      (Multiplicative.ofAdd 0) = 0 at hc0
  rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, RelativeWeylInvariant.coeff_laurentBasis,
    RelativeWeylInvariant.coeff_laurentBasis] at hc0
  have hne : (fun _ : Fin (m + 2) ↦ (1 : ℤ)) ≠ 0 := fun hc ↦
    one_ne_zero (congrFun hc (0 : Fin (m + 2)))
  simp only [hne, ↓reduceIte, zero_sub, neg_eq_zero] at hc0
  exact one_ne_zero hc0

/-- Explicit rank-$2$ kernel witness over $\mathbb{Z}$: $Z_0 Z_1 - 1 \neq 0$ maps to $0$. -/
theorem unramifiedBaseChange_two_kernel_witness :
    let K2 : RelativeWeylInvariant.permInvariantSubalgebra 2 ℤ := detLaurentElem 2 ℤ - 1
    K2.val = RelativeWeylInvariant.coordX 0 * RelativeWeylInvariant.coordX 1 - 1 ∧
      K2 ≠ 0 ∧ unramifiedBaseChangeHom 2 ℤ K2 = 0 := by
  intro K2
  have hval : K2.val = RelativeWeylInvariant.coordX 0 * RelativeWeylInvariant.coordX 1 - 1 := by
    change RelativeWeylInvariant.laurentBasis ℤ (fun _ : Fin 2 ↦ 1) - 1 =
      RelativeWeylInvariant.laurentBasis ℤ (RelativeWeylInvariant.basisCochar 0) *
        RelativeWeylInvariant.laurentBasis ℤ (RelativeWeylInvariant.basisCochar 1) - 1
    rw [← RelativeWeylInvariant.laurentBasis_add]
    congr 2
    funext i
    fin_cases i
    · decide
    · decide
  refine ⟨hval, fun hz ↦ ?_, unramifiedBaseChangeHom_det_sub_one_eq_zero 2 ℤ⟩
  have hc := congrArg (fun g : RelativeWeylInvariant.TorusLaurent 2 ℤ ↦
    g.coeff (Multiplicative.ofAdd (0 : Fin 2 → ℤ))) (congrArg Subtype.val hz)
  change (RelativeWeylInvariant.laurentBasis ℤ (fun _ : Fin 2 ↦ 1) -
      RelativeWeylInvariant.laurentBasis ℤ (0 : Fin 2 → ℤ)).coeff
      (Multiplicative.ofAdd 0) = 0 at hc
  rw [MonoidAlgebra.coeff_sub, Finsupp.sub_apply, RelativeWeylInvariant.coeff_laurentBasis,
    RelativeWeylInvariant.coeff_laurentBasis] at hc
  have hne : (fun _ : Fin 2 ↦ (1 : ℤ)) ≠ 0 := by decide
  simp [hne] at hc

/-- Sharpness: $Z_0 \in \mathcal{L}_2(\mathbb{Z})$ is not $S_2$-invariant. -/
theorem coordX_zero_not_mem_permInvariant_two :
    (RelativeWeylInvariant.coordX 0 : RelativeWeylInvariant.TorusLaurent 2 ℤ) ∉
      RelativeWeylInvariant.permInvariantSubalgebra 2 ℤ := by
  intro hmem
  have hw := hmem (Equiv.swap 0 1)
  change RelativeWeylInvariant.weylAlgEquiv (RelativeWeylInvariant.ofPerm (Equiv.swap 0 1))
    (RelativeWeylInvariant.laurentBasis ℤ (RelativeWeylInvariant.basisCochar 0)) =
    RelativeWeylInvariant.laurentBasis ℤ (RelativeWeylInvariant.basisCochar 0) at hw
  rw [RelativeWeylInvariant.weylAlgEquiv_laurentBasis,
    RelativeWeylInvariant.ofPerm_smul_basisCochar, Equiv.swap_apply_left] at hw
  have hc := congrArg (fun f : RelativeWeylInvariant.TorusLaurent 2 ℤ ↦
    f.coeff (Multiplicative.ofAdd (RelativeWeylInvariant.basisCochar 0))) hw
  rw [RelativeWeylInvariant.coeff_laurentBasis, RelativeWeylInvariant.coeff_laurentBasis] at hc
  have hne : RelativeWeylInvariant.basisCochar (1 : Fin 2) ≠
      RelativeWeylInvariant.basisCochar 0 := by decide
  simp [hne] at hc

/-- Sharpness: `baseChangeLaurentHom 2 ℤ` maps $Z_0$ to $X_0 \notin
\mathrm{weylInvariantSubalgebra}\,1\,\mathbb{Z}$. -/
theorem baseChangeLaurentHom_coordX_zero_not_mem_weylInvariant :
    baseChangeLaurentHom 2 ℤ (RelativeWeylInvariant.coordX 0) =
        RelativeWeylInvariant.coordX 0 ∧
      baseChangeLaurentHom 2 ℤ (RelativeWeylInvariant.coordX 0) ∉
        RelativeWeylInvariant.weylInvariantSubalgebra 1 ℤ := by
  have himg : baseChangeLaurentHom 2 ℤ (RelativeWeylInvariant.coordX (R := ℤ) (0 : Fin 2)) =
      RelativeWeylInvariant.coordX (R := ℤ) (0 : Fin 1) :=
    baseChangeLaurentHom_coordX_castLE 2 ℤ (0 : Fin 1)
  refine ⟨himg, ?_⟩
  rw [himg]
  intro hmem
  have hc := congrArg (fun f : RelativeWeylInvariant.TorusLaurent 1 ℤ ↦
    f.coeff (Multiplicative.ofAdd (RelativeWeylInvariant.basisCochar 0)))
    (hmem (RelativeWeylInvariant.coordSignFlip 0))
  rw [RelativeWeylInvariant.coeff_weylAlgEquiv] at hc
  have hact : (RelativeWeylInvariant.coordSignFlip (0 : Fin 1))⁻¹ •
      RelativeWeylInvariant.basisCochar (0 : Fin 1) =
      -RelativeWeylInvariant.basisCochar (0 : Fin 1) := by decide
  rw [hact] at hc
  change (RelativeWeylInvariant.laurentBasis ℤ (RelativeWeylInvariant.basisCochar 0)).coeff _ =
    (RelativeWeylInvariant.laurentBasis ℤ (RelativeWeylInvariant.basisCochar 0)).coeff _ at hc
  rw [RelativeWeylInvariant.coeff_laurentBasis, RelativeWeylInvariant.coeff_laurentBasis] at hc
  have hne : RelativeWeylInvariant.basisCochar (0 : Fin 1) ≠
      -RelativeWeylInvariant.basisCochar 0 := by decide
  simp [hne] at hc

/-- Concrete evaluations over $\mathbb{Q}$ in ranks $n = 2, 3, 4$ recovering the base-change traces
$5/2$, $7/2$, and $35/6$. -/
theorem witness_baseChange_evaluations_rat :
    RelativeWeylInvariant.evalTorusLaurent (R := ℚ) ![SatakeBaseChange.twoUnitQ]
        (unramifiedBaseChangeHom 2 ℚ (glEsymmElem 2 ℚ 1)).val = 5 / 2 ∧
      RelativeWeylInvariant.evalTorusLaurent (R := ℚ) ![SatakeBaseChange.twoUnitQ]
        (unramifiedBaseChangeHom 3 ℚ (glEsymmElem 3 ℚ 1)).val = 7 / 2 ∧
      RelativeWeylInvariant.evalTorusLaurent (R := ℚ)
        ![SatakeBaseChange.twoUnitQ, SatakeBaseChange.threeUnitQ]
        (unramifiedBaseChangeHom 4 ℚ (glEsymmElem 4 ℚ 1)).val = 35 / 6 := by
  have he1 : ∀ (n : ℕ) (α : Fin (n / 2) → ℚˣ),
      RelativeWeylInvariant.evalTorusLaurent (R := ℚ) α
        (unramifiedBaseChangeHom n ℚ (glEsymmElem n ℚ 1)).val =
        ∑ i : Fin n, (SatakeBaseChange.satakeBaseChangeDiag n α i : ℚ) := fun n α ↦ by
    rw [eval_unramifiedBaseChangeHom_eq_satakeBaseChangeDiag]
    change RelativeWeylInvariant.evalTorusLaurent (R := ℚ)
        (SatakeBaseChange.satakeBaseChangeDiag n α)
        (MvPolynomial.aeval (R := ℚ) (RelativeWeylInvariant.coordX (R := ℚ))
          (MvPolynomial.esymm (Fin n) ℚ 1)) = _
    rw [MvPolynomial.esymm_one, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [MvPolynomial.aeval_X, RelativeWeylInvariant.evalTorusLaurent_coordX]
  refine ⟨?_, ?_, ?_⟩
  · let α2 : Fin 1 → ℚˣ := ![SatakeBaseChange.twoUnitQ]
    have d20 : SatakeBaseChange.satakeBaseChangeDiag 2 α2 0 = SatakeBaseChange.twoUnitQ :=
      SatakeBaseChange.satakeBaseChangeDiag_castLE 2 α2 0
    have d21 : SatakeBaseChange.satakeBaseChangeDiag 2 α2 1 = (SatakeBaseChange.twoUnitQ)⁻¹ :=
      SatakeBaseChange.satakeBaseChangeDiag_rev_castLE 2 α2 0
    rw [he1 2 α2, Fin.sum_univ_two, d20, d21]
    change (2 : ℚ) + 1 / 2 = 5 / 2
    norm_num
  · let α3 : Fin 1 → ℚˣ := ![SatakeBaseChange.twoUnitQ]
    have d30 : SatakeBaseChange.satakeBaseChangeDiag 3 α3 0 = SatakeBaseChange.twoUnitQ :=
      SatakeBaseChange.satakeBaseChangeDiag_castLE 3 α3 0
    have d31 : SatakeBaseChange.satakeBaseChangeDiag 3 α3 1 = 1 :=
      SatakeBaseChange.satakeBaseChangeDiag_odd_mid 1 α3
    have d32 : SatakeBaseChange.satakeBaseChangeDiag 3 α3 2 = (SatakeBaseChange.twoUnitQ)⁻¹ :=
      SatakeBaseChange.satakeBaseChangeDiag_rev_castLE 3 α3 0
    rw [he1 3 α3, Fin.sum_univ_three, d30, d31, d32]
    change (2 : ℚ) + 1 + 1 / 2 = 7 / 2
    norm_num
  · let α4 : Fin 2 → ℚˣ := ![SatakeBaseChange.twoUnitQ, SatakeBaseChange.threeUnitQ]
    have d40 : SatakeBaseChange.satakeBaseChangeDiag 4 α4 0 = SatakeBaseChange.twoUnitQ :=
      SatakeBaseChange.satakeBaseChangeDiag_castLE 4 α4 0
    have d41 : SatakeBaseChange.satakeBaseChangeDiag 4 α4 1 = SatakeBaseChange.threeUnitQ :=
      SatakeBaseChange.satakeBaseChangeDiag_castLE 4 α4 1
    have d42 : SatakeBaseChange.satakeBaseChangeDiag 4 α4 2 = (SatakeBaseChange.threeUnitQ)⁻¹ :=
      SatakeBaseChange.satakeBaseChangeDiag_rev_castLE 4 α4 1
    have d43 : SatakeBaseChange.satakeBaseChangeDiag 4 α4 3 = (SatakeBaseChange.twoUnitQ)⁻¹ :=
      SatakeBaseChange.satakeBaseChangeDiag_rev_castLE 4 α4 0
    rw [he1 4 α4, Fin.sum_univ_four, d40, d41, d42, d43]
    change (2 : ℚ) + 3 + 1 / 3 + 1 / 2 = 35 / 6
    norm_num

end UnramifiedBaseChange

end UnramifiedUnitarySatake

end
