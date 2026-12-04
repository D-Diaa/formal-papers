module

public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Codisjoint Kernels and Chinese Remainder Equivalences for Submodules

This module develops joint surjectivity and quotient-by-intersection linear equivalences for pairs
of linear maps and codisjoint submodules:
- joint surjectivity `LinearMap.surjective_prod_of_codisjoint_ker` of the product map
  $(f, g) : U \to V \times W$ over any semiring $k$ when $U$ is an additive commutative group and
  $f, g$ are surjective with codisjoint kernels;
- the canonical $k$-linear equivalence `LinearMap.quotientKerProdEquivRangeProd` identifying
  $U / (\ker(f) \cap \ker(g))$ with $\mathrm{im}(f, g)$ over any ring $k$;
- the Chinese remainder $k$-linear equivalence `LinearMap.quotientInfKerEquivProd` identifying
  $U / (\ker(f) \cap \ker(g))$ with $V \times W$ for surjective $f, g$ with codisjoint kernels;
- the Chinese remainder $k$-linear equivalence `Submodule.quotientInfEquivProdQuotient` identifying
  $U / (K \cap L)$ with $(U / K) \times (U / L)$ for codisjoint submodules $K, L \le U$, together
  with `Submodule.factor` coordinate and inverse characterizations;
- a concrete $\mathbb{Z}$-module example `Submodule.intTwoThreeQuotientInfEquiv` for
  $2\mathbb{Z}$ and $3\mathbb{Z}$.

## Main declarations

- `LinearMap.surjective_prod_of_codisjoint_ker`: surjectivity of `f.prod g` from surjectivity of
  `f`, `g` and `Codisjoint (LinearMap.ker f) (LinearMap.ker g)` over any semiring.
- `LinearMap.quotientKerProdEquivRangeProd`: canonical linear equivalence
  `(U ⧸ (LinearMap.ker f ⊓ LinearMap.ker g)) ≃ₗ[k] LinearMap.range (f.prod g)`.
- `LinearMap.quotientInfKerEquivProd`: Chinese remainder linear equivalence
  `(U ⧸ (LinearMap.ker f ⊓ LinearMap.ker g)) ≃ₗ[k] V × W` for surjective maps with codisjoint
  kernels.
- `Submodule.quotientInfEquivProdQuotient`: Chinese remainder linear equivalence
  `(U ⧸ (K ⊓ L)) ≃ₗ[k] (U ⧸ K) × (U ⧸ L)` for codisjoint submodules `K` and `L`.
- `Submodule.codisjoint_intMulTwo_intMulThree`, `Submodule.inf_intMulTwo_intMulThree`,
  `Submodule.intTwoThreeQuotientInfEquiv`,
  `Submodule.intTwoThreeQuotientInfEquiv_mk_one_ne_zero`,
  `Submodule.intTwoThreeQuotientInfEquiv_symm_one_zero`,
  `Submodule.intTwoThreeQuotientInfEquiv_symm_one_zero_ne_zero`: concrete example over `ℤ`.
-/

public section

section SurjectiveProdOfCodisjointKer

variable {k U V W : Type*} [Semiring k]
variable [AddCommGroup U] [AddCommMonoid V] [AddCommMonoid W]
variable [Module k U] [Module k V] [Module k W]

namespace LinearMap

/-- Let $k$ be a semiring, let $U$ be a left $k$-module whose underlying additive monoid is an
abelian group, and let $V$ and $W$ be left $k$-modules. If $f : U \to V$ and $g : U \to W$ are
surjective $k$-linear maps with codisjoint kernels, then the product $k$-linear map
$(f, g) : U \to V \times W$ is surjective. -/
theorem surjective_prod_of_codisjoint_ker {f : U →ₗ[k] V} {g : U →ₗ[k] W}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hcod : Codisjoint (LinearMap.ker f) (LinearMap.ker g)) :
    Function.Surjective (f.prod g) := by
  rintro ⟨v, w⟩
  obtain ⟨u₁, rfl⟩ := hf v
  obtain ⟨u₂, rfl⟩ := hg w
  have hmem : u₂ - u₁ ∈ LinearMap.ker f ⊔ LinearMap.ker g := by
    rw [codisjoint_iff.mp hcod]
    trivial
  rcases Submodule.mem_sup.mp hmem with ⟨x, hx, y, hy, hxy⟩
  refine ⟨u₁ + x, Prod.ext ?_ ?_⟩
  · calc
      (f.prod g (u₁ + x)).1 = f u₁ + f x := map_add f u₁ x
      _ = f u₁ + 0 := by rw [LinearMap.mem_ker.mp hx]
      _ = f u₁ := add_zero (f u₁)
  · have hu : u₁ + x + y = u₂ := by rw [add_assoc, hxy, add_sub_cancel]
    calc
      (f.prod g (u₁ + x)).2 = g (u₁ + x) + 0 := (add_zero (g (u₁ + x))).symm
      _ = g (u₁ + x) + g y := by rw [LinearMap.mem_ker.mp hy]
      _ = g (u₁ + x + y) := (map_add g (u₁ + x) y).symm
      _ = g u₂ := congrArg g hu

end LinearMap

end SurjectiveProdOfCodisjointKer

section ProductKernelIntersectionQuotients

variable {k U V W : Type*} [Ring k]
variable [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
variable [Module k U] [Module k V] [Module k W]

namespace LinearMap

/-- For $k$-linear maps $f : U \to V$ and $g : U \to W$ between left $k$-modules over a ring $k$,
the quotient $U / (\ker(f) \cap \ker(g))$ is canonically $k$-linearly equivalent to the range of
the product map $(f, g) : U \to V \times W$. -/
noncomputable def quotientKerProdEquivRangeProd (f : U →ₗ[k] V) (g : U →ₗ[k] W) :
    (U ⧸ (LinearMap.ker f ⊓ LinearMap.ker g)) ≃ₗ[k] LinearMap.range (f.prod g) :=
  Submodule.quotEquivOfEq _ _ (LinearMap.ker_prod f g).symm ≪≫ₗ (f.prod g).quotKerEquivRange

/-- Definitional characterization of `LinearMap.quotientKerProdEquivRangeProd` via
`Submodule.quotEquivOfEq` and `LinearMap.quotKerEquivRange`. -/
theorem quotientKerProdEquivRangeProd_def (f : U →ₗ[k] V) (g : U →ₗ[k] W) :
    quotientKerProdEquivRangeProd f g =
      (Submodule.quotEquivOfEq _ _ (LinearMap.ker_prod f g).symm ≪≫ₗ
        (f.prod g).quotKerEquivRange) :=
  Eq.refl _

/-- Evaluating `LinearMap.quotientKerProdEquivRangeProd` on the quotient class of $u \in U$ yields
$(f(u), g(u))$. -/
@[simp, grind =]
theorem coe_quotientKerProdEquivRangeProd_mk (f : U →ₗ[k] V) (g : U →ₗ[k] W) (u : U) :
    (quotientKerProdEquivRangeProd f g (Submodule.Quotient.mk u) : V × W) = (f u, g u) :=
  Eq.refl _

/-- Applying the inverse of `LinearMap.quotientKerProdEquivRangeProd` to $(f(u), g(u))$ recovers
the quotient class of $u \in U$. -/
@[simp, grind =]
theorem quotientKerProdEquivRangeProd_symm_apply (f : U →ₗ[k] V) (g : U →ₗ[k] W) (u : U)
    (hu : (f u, g u) ∈ LinearMap.range (f.prod g)) :
    (quotientKerProdEquivRangeProd f g).symm ⟨(f u, g u), hu⟩ = Submodule.Quotient.mk u :=
  (quotientKerProdEquivRangeProd f g).symm_apply_apply (Submodule.Quotient.mk u)

/-- Chinese remainder equivalence for $k$-linear maps over a ring $k$: if $f : U \to V$ and
$g : U \to W$ are surjective with codisjoint kernels, then $U / (\ker(f) \cap \ker(g))$ is
canonically $k$-linearly equivalent to $V \times W$. -/
noncomputable def quotientInfKerEquivProd {f : U →ₗ[k] V} {g : U →ₗ[k] W}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hcod : Codisjoint (LinearMap.ker f) (LinearMap.ker g)) :
    (U ⧸ (LinearMap.ker f ⊓ LinearMap.ker g)) ≃ₗ[k] V × W :=
  Submodule.quotEquivOfEq _ _ (LinearMap.ker_prod f g).symm ≪≫ₗ
    (f.prod g).quotKerEquivOfSurjective (surjective_prod_of_codisjoint_ker hf hg hcod)

/-- Definitional characterization of `LinearMap.quotientInfKerEquivProd` via
`Submodule.quotEquivOfEq` and `LinearMap.quotKerEquivOfSurjective`. -/
theorem quotientInfKerEquivProd_def {f : U →ₗ[k] V} {g : U →ₗ[k] W}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hcod : Codisjoint (LinearMap.ker f) (LinearMap.ker g)) :
    quotientInfKerEquivProd hf hg hcod =
      (Submodule.quotEquivOfEq _ _ (LinearMap.ker_prod f g).symm ≪≫ₗ
        (f.prod g).quotKerEquivOfSurjective (surjective_prod_of_codisjoint_ker hf hg hcod)) :=
  Eq.refl _

/-- Evaluating `LinearMap.quotientInfKerEquivProd` on the quotient class of $u \in U$ yields
$(f(u), g(u))$. -/
@[simp, grind =]
theorem quotientInfKerEquivProd_mk {f : U →ₗ[k] V} {g : U →ₗ[k] W}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hcod : Codisjoint (LinearMap.ker f) (LinearMap.ker g)) (u : U) :
    quotientInfKerEquivProd hf hg hcod (Submodule.Quotient.mk u) = (f u, g u) :=
  Eq.refl _

/-- Precomposing `LinearMap.quotientInfKerEquivProd` with `Submodule.mkQ` on
$\ker(f) \cap \ker(g)$ yields the product map `f.prod g`. -/
@[simp, grind =]
theorem quotientInfKerEquivProd_comp_mkQ {f : U →ₗ[k] V} {g : U →ₗ[k] W}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hcod : Codisjoint (LinearMap.ker f) (LinearMap.ker g)) :
    (quotientInfKerEquivProd hf hg hcod).toLinearMap ∘ₗ
        (LinearMap.ker f ⊓ LinearMap.ker g).mkQ =
      f.prod g :=
  Eq.refl _

/-- Evaluating the inverse of `LinearMap.quotientInfKerEquivProd` on $(f(u), g(u))$ recovers the
quotient class of $u \in U$. -/
@[simp, grind =]
theorem quotientInfKerEquivProd_symm_apply {f : U →ₗ[k] V} {g : U →ₗ[k] W}
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    (hcod : Codisjoint (LinearMap.ker f) (LinearMap.ker g)) (u : U) :
    (quotientInfKerEquivProd hf hg hcod).symm (f u, g u) = Submodule.Quotient.mk u :=
  (quotientInfKerEquivProd hf hg hcod).symm_apply_apply (Submodule.Quotient.mk u)

end LinearMap

namespace Submodule

/-- Chinese remainder equivalence for codisjoint submodules $K, L \le U$ over a ring $k$,
identifying $U / (K \cap L)$ with $(U / K) \times (U / L)$. -/
noncomputable def quotientInfEquivProdQuotient {K L : Submodule k U} (hcod : Codisjoint K L) :
    (U ⧸ (K ⊓ L)) ≃ₗ[k] (U ⧸ K) × (U ⧸ L) :=
  Submodule.quotEquivOfEq _ _ (by rw [Submodule.ker_mkQ, Submodule.ker_mkQ]) ≪≫ₗ
    LinearMap.quotientInfKerEquivProd K.mkQ_surjective L.mkQ_surjective
      (by rwa [Submodule.ker_mkQ, Submodule.ker_mkQ])

/-- Definitional characterization of `Submodule.quotientInfEquivProdQuotient` via
`LinearMap.quotientInfKerEquivProd` applied to `K.mkQ` and `L.mkQ`. -/
theorem quotientInfEquivProdQuotient_def {K L : Submodule k U} (hcod : Codisjoint K L) :
    quotientInfEquivProdQuotient hcod =
      (Submodule.quotEquivOfEq _ _ (by rw [Submodule.ker_mkQ, Submodule.ker_mkQ]) ≪≫ₗ
        LinearMap.quotientInfKerEquivProd K.mkQ_surjective L.mkQ_surjective
          (by rwa [Submodule.ker_mkQ, Submodule.ker_mkQ])) :=
  Eq.refl _

/-- Evaluating `Submodule.quotientInfEquivProdQuotient` on the quotient class of $u \in U$ yields
$(\overline{u}, \overline{u}) \in (U / K) \times (U / L)$. -/
@[simp, grind =]
theorem quotientInfEquivProdQuotient_mk {K L : Submodule k U} (hcod : Codisjoint K L) (u : U) :
    quotientInfEquivProdQuotient hcod (Submodule.Quotient.mk u) =
      (Submodule.Quotient.mk u, Submodule.Quotient.mk u) :=
  Eq.refl _

/-- The first coordinate of `Submodule.quotientInfEquivProdQuotient` at $q \in U / (K \cap L)$ is
its image under `Submodule.factor` along $K \cap L \le K$. -/
@[simp, grind =]
theorem quotientInfEquivProdQuotient_fst {K L : Submodule k U} (hcod : Codisjoint K L)
    (q : U ⧸ (K ⊓ L)) :
    (quotientInfEquivProdQuotient hcod q).1 = Submodule.factor inf_le_left q :=
  Quotient.inductionOn' q fun _ ↦ rfl

/-- The second coordinate of `Submodule.quotientInfEquivProdQuotient` at $q \in U / (K \cap L)$ is
its image under `Submodule.factor` along $K \cap L \le L$. -/
@[simp, grind =]
theorem quotientInfEquivProdQuotient_snd {K L : Submodule k U} (hcod : Codisjoint K L)
    (q : U ⧸ (K ⊓ L)) :
    (quotientInfEquivProdQuotient hcod q).2 = Submodule.factor inf_le_right q :=
  Quotient.inductionOn' q fun _ ↦ rfl

/-- Evaluating `Submodule.quotientInfEquivProdQuotient` at any $q \in U / (K \cap L)$ equals the
pair of its quotient factor images along $K \cap L \le K$ and $K \cap L \le L$. -/
theorem quotientInfEquivProdQuotient_apply {K L : Submodule k U} (hcod : Codisjoint K L)
    (q : U ⧸ (K ⊓ L)) :
    quotientInfEquivProdQuotient hcod q =
      (Submodule.factor inf_le_left q, Submodule.factor inf_le_right q) :=
  Prod.ext (quotientInfEquivProdQuotient_fst hcod q) (quotientInfEquivProdQuotient_snd hcod q)

/-- Projecting the inverse of `Submodule.quotientInfEquivProdQuotient` at any pair
$p \in (U / K) \times (U / L)$ to $U / K$ via `Submodule.factor` recovers $p_1$. -/
@[simp, grind =]
theorem factor_left_quotientInfEquivProdQuotient_symm {K L : Submodule k U}
    (hcod : Codisjoint K L) (p : (U ⧸ K) × (U ⧸ L)) :
    Submodule.factor inf_le_left ((quotientInfEquivProdQuotient hcod).symm p) = p.1 := by
  rw [← quotientInfEquivProdQuotient_fst hcod, LinearEquiv.apply_symm_apply]

/-- Projecting the inverse of `Submodule.quotientInfEquivProdQuotient` at any pair
$p \in (U / K) \times (U / L)$ to $U / L$ via `Submodule.factor` recovers $p_2$. -/
@[simp, grind =]
theorem factor_right_quotientInfEquivProdQuotient_symm {K L : Submodule k U}
    (hcod : Codisjoint K L) (p : (U ⧸ K) × (U ⧸ L)) :
    Submodule.factor inf_le_right ((quotientInfEquivProdQuotient hcod).symm p) = p.2 := by
  rw [← quotientInfEquivProdQuotient_snd hcod, LinearEquiv.apply_symm_apply]

/-- Evaluating the inverse of `Submodule.quotientInfEquivProdQuotient` on a diagonal pair
$(\overline{u}, \overline{u}) \in (U / K) \times (U / L)$ recovers the quotient class of
$u \in U$. -/
@[simp, grind =]
theorem quotientInfEquivProdQuotient_symm_mk {K L : Submodule k U} (hcod : Codisjoint K L)
    (u : U) :
    (quotientInfEquivProdQuotient hcod).symm
        (Submodule.Quotient.mk u, Submodule.Quotient.mk u) =
      Submodule.Quotient.mk u :=
  (quotientInfEquivProdQuotient hcod).symm_apply_apply (Submodule.Quotient.mk u)

end Submodule

end ProductKernelIntersectionQuotients

section IntCodisjointQuotientWitness

namespace Submodule

/-- The submodules $2\mathbb{Z}$ and $3\mathbb{Z}$ of $\mathbb{Z}$ are codisjoint:
$2\mathbb{Z} + 3\mathbb{Z} = \mathbb{Z}$. -/
theorem codisjoint_intMulTwo_intMulThree :
    Codisjoint (LinearMap.range (LinearMap.lsmul ℤ ℤ (2 : ℤ)))
      (LinearMap.range (LinearMap.lsmul ℤ ℤ (3 : ℤ))) := by
  refine codisjoint_iff.mpr (eq_top_iff.mpr fun n _ ↦ Submodule.mem_sup.mpr ?_)
  exact ⟨2 * (-n), ⟨-n, rfl⟩, 3 * n, ⟨n, rfl⟩, by omega⟩

/-- The intersection of $2\mathbb{Z}$ and $3\mathbb{Z}$ in $\mathbb{Z}$ equals $6\mathbb{Z}$. -/
theorem inf_intMulTwo_intMulThree :
    LinearMap.range (LinearMap.lsmul ℤ ℤ (2 : ℤ)) ⊓
        LinearMap.range (LinearMap.lsmul ℤ ℤ (3 : ℤ)) =
      LinearMap.range (LinearMap.lsmul ℤ ℤ (6 : ℤ)) := by
  ext n
  simp only [Submodule.mem_inf, LinearMap.mem_range, LinearMap.lsmul_apply, smul_eq_mul]
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨a - b, by omega⟩
  · rintro ⟨c, rfl⟩
    exact ⟨⟨3 * c, by omega⟩, ⟨2 * c, by omega⟩⟩

/-- Concrete Chinese remainder $\mathbb{Z}$-linear equivalence identifying
$\mathbb{Z} / (2\mathbb{Z} \cap 3\mathbb{Z})$ with
$(\mathbb{Z} / 2\mathbb{Z}) \times (\mathbb{Z} / 3\mathbb{Z})$. -/
noncomputable def intTwoThreeQuotientInfEquiv :
    (ℤ ⧸ (LinearMap.range (LinearMap.lsmul ℤ ℤ (2 : ℤ)) ⊓
        LinearMap.range (LinearMap.lsmul ℤ ℤ (3 : ℤ)))) ≃ₗ[ℤ]
      (ℤ ⧸ LinearMap.range (LinearMap.lsmul ℤ ℤ (2 : ℤ))) ×
        (ℤ ⧸ LinearMap.range (LinearMap.lsmul ℤ ℤ (3 : ℤ))) :=
  quotientInfEquivProdQuotient codisjoint_intMulTwo_intMulThree

/-- Definitional characterization of `Submodule.intTwoThreeQuotientInfEquiv` as
`Submodule.quotientInfEquivProdQuotient` applied to
`Submodule.codisjoint_intMulTwo_intMulThree`. -/
theorem intTwoThreeQuotientInfEquiv_def :
    intTwoThreeQuotientInfEquiv =
      quotientInfEquivProdQuotient codisjoint_intMulTwo_intMulThree :=
  Eq.refl _

/-- Evaluating `Submodule.intTwoThreeQuotientInfEquiv` at the class of $1 \in \mathbb{Z}$ yields
$(\overline{1}, \overline{1})$. -/
theorem intTwoThreeQuotientInfEquiv_mk_one :
    intTwoThreeQuotientInfEquiv (Submodule.Quotient.mk (1 : ℤ)) =
      (Submodule.Quotient.mk (1 : ℤ), Submodule.Quotient.mk (1 : ℤ)) :=
  Eq.refl _

/-- The image of $\overline{1} \in \mathbb{Z} / (2\mathbb{Z} \cap 3\mathbb{Z})$ under
`Submodule.intTwoThreeQuotientInfEquiv` is nonzero. -/
theorem intTwoThreeQuotientInfEquiv_mk_one_ne_zero :
    intTwoThreeQuotientInfEquiv (Submodule.Quotient.mk (1 : ℤ)) ≠ 0 := by
  intro h
  have h1 :
      (Submodule.Quotient.mk (1 : ℤ) :
        ℤ ⧸ LinearMap.range (LinearMap.lsmul ℤ ℤ (2 : ℤ))) = 0 :=
    congrArg Prod.fst h
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_range] at h1
  obtain ⟨m, hm⟩ := h1
  simp only [LinearMap.lsmul_apply, smul_eq_mul] at hm
  omega

/-- The inverse of `Submodule.intTwoThreeQuotientInfEquiv` maps $(\overline{1}, 0)$ in
$(\mathbb{Z} / 2\mathbb{Z}) \times (\mathbb{Z} / 3\mathbb{Z})$ to the residue class $\overline{3}$
in $\mathbb{Z} / (2\mathbb{Z} \cap 3\mathbb{Z})$. -/
theorem intTwoThreeQuotientInfEquiv_symm_one_zero :
    intTwoThreeQuotientInfEquiv.symm (Submodule.Quotient.mk (1 : ℤ), 0) =
      Submodule.Quotient.mk (3 : ℤ) := by
  rw [LinearEquiv.symm_apply_eq, intTwoThreeQuotientInfEquiv_def,
    quotientInfEquivProdQuotient_mk]
  refine Prod.ext ?_ ?_
  · symm
    rw [Submodule.Quotient.eq]
    exact ⟨1, rfl⟩
  · symm
    rw [Submodule.Quotient.mk_eq_zero]
    exact ⟨1, rfl⟩

/-- The inverse image of $(\overline{1}, 0)$ under `Submodule.intTwoThreeQuotientInfEquiv` is
nonzero in $\mathbb{Z} / (2\mathbb{Z} \cap 3\mathbb{Z})$. -/
theorem intTwoThreeQuotientInfEquiv_symm_one_zero_ne_zero :
    intTwoThreeQuotientInfEquiv.symm (Submodule.Quotient.mk (1 : ℤ), 0) ≠ 0 := by
  rw [intTwoThreeQuotientInfEquiv_symm_one_zero]
  intro h
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_inf, LinearMap.mem_range] at h
  obtain ⟨⟨m, hm⟩, -⟩ := h
  simp only [LinearMap.lsmul_apply, smul_eq_mul] at hm
  omega

/-- Projecting the inverse image of $(\overline{1}, 0)$ under
`Submodule.intTwoThreeQuotientInfEquiv` onto $\mathbb{Z} / 2\mathbb{Z}$ recovers $\overline{1}$. -/
theorem factor_left_intTwoThreeQuotientInfEquiv_symm_one_zero :
    Submodule.factor inf_le_left
        (intTwoThreeQuotientInfEquiv.symm (Submodule.Quotient.mk (1 : ℤ), 0)) =
      Submodule.Quotient.mk (1 : ℤ) :=
  factor_left_quotientInfEquivProdQuotient_symm codisjoint_intMulTwo_intMulThree
    (Submodule.Quotient.mk (1 : ℤ), 0)

/-- Projecting the inverse image of $(\overline{1}, 0)$ under
`Submodule.intTwoThreeQuotientInfEquiv` onto $\mathbb{Z} / 3\mathbb{Z}$ recovers $0$. -/
theorem factor_right_intTwoThreeQuotientInfEquiv_symm_one_zero :
    Submodule.factor inf_le_right
        (intTwoThreeQuotientInfEquiv.symm (Submodule.Quotient.mk (1 : ℤ), 0)) =
      0 :=
  factor_right_quotientInfEquivProdQuotient_symm codisjoint_intMulTwo_intMulThree
    (Submodule.Quotient.mk (1 : ℤ), 0)

end Submodule

end IntCodisjointQuotientWitness
