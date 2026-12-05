module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaSignEngine

/-!
# Certified Critical-Line Zero Block 5

Pure-`Nat` kernel-verified sign-change certificate block 5 for `hardyZ` on
`[4331622/1024, 4892672/1024]`, yielding 573 distinct critical-line zeros.
-/

@[expose] public section

namespace ExplicitPrimeAbundancy

private def lf (m t a n : ℕ) (b : Bool) : CertTree := .leaf m t a n b

private def nd2 (x y : CertTree) : CertTree := .node x y

private def nd3 (x y z : CertTree) : CertTree := .node (.node x y) z

private def nd4 (w x y z : CertTree) : CertTree := .node (.node w x) (.node y z)

private def certTree5a : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 4331622 16 35 false) (lf 1 4332380 16 41 true))
          (nd2 (lf 1 4333568 16 31 false) (lf 1 4334879 16 31 true))
          (nd2 (lf 1 4336005 16 37 false) (lf 1 4336763 16 35 true))
          (nd2 (lf 1 4337766 16 35 false) (lf 1 4338708 16 37 true)))
        (nd4
          (nd2 (lf 1 4339671 16 35 false) (lf 1 4340572 16 37 true))
          (nd2 (lf 1 4341596 16 33 false) (lf 1 4342620 16 39 true))
          (nd2 (lf 1 4343296 16 37 false) (lf 1 4344566 16 31 true))
          (nd2 (lf 1 4345856 16 33 false) (lf 1 4346880 16 35 true)))
        (nd4
          (nd2 (lf 1 4347720 16 41 false) (lf 1 4348498 16 35 true))
          (nd2 (lf 1 4349420 16 37 false) (lf 1 4350341 16 35 true))
          (nd2 (lf 1 4351345 16 33 false) (lf 1 4352451 16 33 true))
          (nd2 (lf 1 4353577 16 33 false) (lf 1 4354683 16 33 true)))
        (nd4
          (nd2 (lf 2 4355625 16 54 false) (lf 1 4356321 16 35 true))
          (nd2 (lf 1 4357509 16 33 false) (lf 1 4358676 16 37 true))
          (nd2 (lf 1 4359332 16 41 false) (lf 1 4360172 16 35 true))
          (nd2 (lf 1 4361073 16 35 false) (lf 1 4362301 16 31 true))))
      (nd4
        (nd4
          (nd2 (lf 1 4363551 16 33 false) (lf 1 4364575 16 33 true))
          (nd2 (lf 1 4365578 16 35 false) (lf 1 4366418 16 41 true))
          (nd2 (lf 1 4367176 16 37 false) (lf 1 4368118 16 35 true))
          (nd2 (lf 1 4369183 16 33 false) (lf 1 4370227 16 35 true)))
        (nd4
          (nd2 (lf 1 4371231 16 33 false) (lf 1 4372255 16 35 true))
          (nd2 (lf 1 4373238 16 33 false) (lf 1 4374364 16 33 true))
          (nd2 (lf 1 4375470 16 37 false) (lf 1 4376207 16 37 true))
          (nd2 (lf 1 4377149 16 35 false) (lf 1 4378092 16 37 true)))
        (nd4
          (nd2 (lf 1 4378952 16 35 false) (lf 1 4379771 16 35 true))
          (nd2 (lf 1 4381143 16 31 false) (lf 1 4382536 16 37 true))
          (nd2 (lf 1 4383273 16 37 false) (lf 1 4384051 16 37 true))
          (nd2 (lf 1 4385055 16 33 false) (lf 1 4386017 16 37 true)))
        (nd4
          (nd2 (lf 1 4387000 16 33 false) (lf 1 4388045 16 37 true))
          (nd2 (lf 1 4388782 16 37 false) (lf 1 4389888 16 33 true))
          (nd2 (lf 1 4390994 16 35 false) (lf 1 4392079 16 33 true))
          (nd2 (lf 1 4393185 16 35 false) (lf 1 4394127 16 35 true))))
      (nd4
        (nd4
          (nd2 (lf 1 4395090 16 37 false) (lf 2 4395782 16 54 true))
          (nd2 (lf 1 4396503 16 37 false) (lf 1 4397732 16 33 true))
          (nd2 (lf 1 4398879 16 33 false) (lf 1 4399882 16 33 true))
          (nd2 (lf 1 4401009 16 33 false) (lf 1 4402033 16 39 true)))
        (nd4
          (nd2 (lf 1 4402811 16 35 false) (lf 1 4403773 16 35 true))
          (nd2 (lf 1 4404818 16 35 false) (lf 1 4405862 16 35 true))
          (nd2 (lf 1 4406641 16 41 false) (lf 1 4407480 16 35 true))
          (nd2 (lf 1 4408504 16 33 false) (lf 1 4409795 16 31 true)))
        (nd4
          (nd2 (lf 1 4411085 16 37 false) (lf 1 4411904 16 35 true))
          (nd2 (lf 2 4412657 16 54 false) (lf 1 4413542 16 35 true))
          (nd2 (lf 1 4414587 16 35 false) (lf 1 4415447 16 37 true))
          (nd2 (lf 1 4416410 16 33 false) (lf 1 4417618 16 33 true)))
        (nd4
          (nd2 (lf 1 4418724 16 35 false) (lf 1 4419604 16 35 true))
          (nd2 (lf 1 4420547 16 35 false) (lf 1 4421673 16 33 true))
          (nd2 (lf 1 4422779 16 39 false) (lf 1 4423475 16 37 true))
          (nd2 (lf 1 4424356 16 37 false) (lf 1 4425298 16 35 true))))
      (nd4
        (nd4
          (nd2 (lf 1 4426138 16 37 false) (lf 1 4427407 16 31 true))
          (nd2 (lf 1 4428677 16 35 false) (lf 1 4429619 16 35 true))
          (nd2 (lf 1 4430623 16 35 false) (lf 1 4431401 16 45 true))
          (nd2 (lf 1 4432138 16 37 false) (lf 1 4433265 16 33 true)))
        (nd4
          (nd2 (lf 1 4434371 16 35 false) (lf 1 4435292 16 35 true))
          (nd2 (lf 1 4436070 16 39 false) (lf 1 4437238 16 31 true))
          (nd2 (lf 1 4438487 16 33 false) (lf 1 4439388 16 37 true))
          (nd2 (lf 1 4440371 16 33 false) (lf 1 4441375 16 43 true)))
        (nd4
          (nd2 (lf 1 4442194 16 35 false) (lf 1 4443013 16 43 true))
          (nd2 (lf 1 4443832 16 35 false) (lf 1 4445000 16 33 true))
          (nd2 (lf 1 4446269 16 31 false) (lf 1 4447437 16 37 true))
          (nd2 (lf 1 4448215 16 37 false) (lf 1 4449096 16 35 true)))
        (nd4
          (nd2 (lf 1 4450058 16 35 false) (lf 1 4451144 16 35 true))
          (nd2 (lf 2 4452020 16 55 false) (lf 1 4452864 16 35 true))
          (nd2 (lf 1 4453888 16 35 false) (lf 1 4454871 16 35 true))
          (nd2 (lf 1 4455895 16 33 false) (lf 1 4457144 16 31 true)))))
    (nd2
      (nd4
        (nd2 (lf 1 4458414 16 39 false) (lf 1 4458988 16 41 true))
        (nd2 (lf 1 4459868 16 35 false) (lf 1 4460749 16 39 true))
        (nd2 (lf 1 4461670 16 35 false) (lf 1 4462776 16 33 true))
        (nd2 (lf 1 4463759 16 35 false) (lf 1 4464906 16 33 true)))
      (nd4
        (nd2 (lf 1 4466012 16 41 false) (lf 1 4466852 16 35 true))
        (nd2 (lf 1 4467855 16 37 false) (lf 1 4468797 16 35 true))
        (nd2 (lf 1 4469842 16 35 false) (lf 1 4470825 16 37 true))
        (lf 1 4471562 16 41 false)))

private theorem certTree5a_ok :
    checkCertTree certTree5a = some (4331622, false, 4471562, false, 142) := by
  decide

private def certTree5b : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 4472259 16 37 true) (lf 1 4473569 16 31 false))
          (nd2 (lf 1 4474921 16 33 true) (lf 1 4475924 16 37 false))
          (nd2 (lf 1 4476723 16 37 true) (lf 1 4477727 16 35 false))
          (nd2 (lf 1 4478607 16 41 true) (lf 1 4479324 16 37 false)))
        (nd4
          (nd2 (lf 1 4480451 16 33 true) (lf 1 4481556 16 35 false))
          (nd2 (lf 1 4482458 16 35 true) (lf 1 4483523 16 33 false))
          (nd2 (lf 1 4484547 16 35 true) (lf 1 4485571 16 33 false))
          (nd2 (lf 1 4486697 16 35 true) (lf 1 4487639 16 37 false)))
        (nd4
          (nd2 (lf 1 4488376 16 39 true) (lf 1 4489216 16 37 false))
          (nd2 (lf 1 4490240 16 35 true) (lf 1 4491100 16 37 false))
          (nd2 (lf 1 4492288 16 31 true) (lf 1 4493599 16 33 false))
          (nd2 (lf 1 4494664 16 37 true) (lf 1 4495401 16 39 false)))
        (nd4
          (nd2 (lf 1 4496097 16 37 true) (lf 1 4497224 16 33 false))
          (nd2 (lf 1 4498350 16 37 true) (lf 1 4499149 16 37 false))
          (nd2 (lf 1 4500050 16 35 true) (lf 1 4501033 16 35 false))
          (nd2 (lf 1 4502139 16 33 true) (lf 1 4503327 16 33 false))))
      (nd4
        (nd4
          (nd2 (lf 1 4504371 16 37 true) (lf 1 4505293 16 35 false))
          (nd2 (lf 1 4506276 16 37 true) (lf 1 4506993 16 43 false))
          (nd2 (lf 1 4507894 16 35 true) (lf 1 4508713 16 39 false))
          (nd2 (lf 1 4509983 16 31 true) (lf 1 4511232 16 37 false)))
        (nd4
          (nd2 (lf 1 4512031 16 35 true) (lf 1 4513075 16 33 false))
          (nd2 (lf 1 4514079 16 37 true) (lf 1 4514980 16 35 false))
          (nd2 (lf 1 4515922 16 37 true) (lf 1 4516925 16 35 false))
          (nd2 (lf 1 4517868 16 39 true) (lf 1 4518687 16 35 false)))
        (nd4
          (nd2 (lf 1 4519547 16 35 true) (lf 1 4520858 16 31 false))
          (nd2 (lf 1 4522168 16 35 true) (lf 1 4523049 16 35 false))
          (nd2 (lf 1 4523930 16 39 true) (lf 1 4524667 16 39 false))
          (nd2 (lf 1 4525568 16 35 true) (lf 1 4526633 16 35 false)))
        (nd4
          (nd2 (lf 1 4527636 16 35 true) (lf 1 4528538 16 35 false))
          (nd2 (lf 1 4529705 16 33 true) (lf 1 4530893 16 35 false))
          (nd2 (lf 1 4531589 16 45 true) (lf 1 4532654 16 33 false))
          (nd2 (lf 1 4533821 16 35 true) (lf 1 4534723 16 37 false))))
      (nd4
        (nd4
          (nd2 (lf 1 4535480 16 39 true) (lf 1 4536238 16 37 false))
          (nd2 (lf 1 4537262 16 33 true) (lf 1 4538409 16 33 false))
          (nd2 (lf 1 4539617 16 33 true) (lf 1 4540785 16 37 false))
          (nd2 (lf 1 4541583 16 37 true) (lf 1 4542444 16 37 false)))
        (nd4
          (nd2 (lf 1 4543386 16 37 true) (lf 1 4544205 16 39 false))
          (nd2 (lf 1 4545311 16 33 true) (lf 1 4546376 16 37 false))
          (nd2 (lf 1 4547195 16 35 true) (lf 1 4548157 16 35 false))
          (nd2 (lf 1 4549304 16 33 true) (lf 1 4550513 16 33 false)))
        (nd4
          (nd2 (lf 1 4551537 16 39 true) (lf 1 4552212 16 39 false))
          (nd2 (lf 1 4553216 16 35 true) (lf 1 4554220 16 41 false))
          (nd2 (lf 1 4554813 16 39 true) (lf 1 4555878 16 33 false))
          (nd2 (lf 1 4557148 16 33 true) (lf 1 4558377 16 35 false)))
        (nd4
          (nd2 (lf 1 4559278 16 39 true) (lf 1 4560097 16 35 false))
          (nd2 (lf 1 4561019 16 37 true) (lf 1 4562043 16 35 false))
          (nd2 (lf 1 4563128 16 37 true) (lf 1 4563948 16 39 false))
          (nd2 (lf 1 4564767 16 37 true) (lf 1 4565750 16 35 false))))
      (nd4
        (nd4
          (nd2 (lf 1 4566897 16 33 true) (lf 1 4568023 16 35 false))
          (nd2 (lf 1 4569088 16 33 true) (lf 1 4570214 16 37 false))
          (nd2 (lf 1 4570972 16 43 true) (lf 1 4571628 16 39 false))
          (nd2 (lf 1 4572549 16 35 true) (lf 1 4573696 16 33 false)))
        (nd4
          (nd2 (lf 1 4574700 16 37 true) (lf 1 4575724 16 34 false))
          (nd2 (lf 1 4576829 16 36 true) (lf 1 4577853 16 34 false))
          (nd2 (lf 2 4578775 16 56 true) (lf 1 4579676 16 34 false))
          (nd2 (lf 1 4580803 16 36 true) (lf 2 4581617 16 56 false)))
        (nd4
          (nd2 (lf 1 4582523 16 36 true) (lf 1 4583444 16 40 false))
          (nd2 (lf 1 4584161 16 36 true) (lf 1 4585574 16 30 false))
          (nd2 (lf 1 4586988 16 38 true) (lf 1 4587663 16 38 false))
          (nd2 (lf 1 4588524 16 36 true) (lf 1 4589466 16 36 false)))
        (nd4
          (nd2 (lf 1 4590387 16 36 true) (lf 1 4591309 16 36 false))
          (nd2 (lf 1 4592251 16 36 true) (lf 1 4593336 16 34 false))
          (nd2 (lf 1 4594381 16 36 true) (lf 1 4595302 16 34 false))
          (nd2 (lf 1 4596388 16 34 true) (lf 1 4597473 16 34 false)))))
    (nd2
      (nd4
        (nd2 (lf 1 4598497 16 36 true) (lf 1 4599378 16 38 false))
        (nd2 (lf 1 4600156 16 40 true) (lf 1 4600975 16 36 false))
        (nd2 (lf 1 4601938 16 36 true) (lf 1 4603064 16 32 false))
        (nd2 (lf 1 4604232 16 34 true) (lf 1 4605358 16 34 false)))
      (nd4
        (nd2 (lf 1 4606382 16 38 true) (lf 1 4607160 16 38 false))
        (nd2 (lf 1 4607898 16 38 true) (lf 1 4608983 16 34 false))
        (nd2 (lf 1 4610130 16 36 true) (lf 1 4611031 16 38 false))
        (nd2 (lf 1 4611625 16 42 true) (lf 1 4612833 16 32 false))))

private theorem certTree5b_ok :
    checkCertTree certTree5b = some (4472259, true, 4612833, false, 143) := by
  decide

private def certTree5c : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 4614021 16 34 true) (lf 1 4615107 16 34 false))
          (nd2 (lf 1 4616151 16 40 true) (lf 1 4616991 16 36 false))
          (nd2 (lf 1 4617892 16 40 true) (lf 1 4618752 16 36 false))
          (nd2 (lf 1 4619530 16 40 true) (lf 1 4620554 16 34 false)))
        (nd4
          (nd2 (lf 1 4621763 16 32 true) (lf 1 4622930 16 34 false))
          (nd2 (lf 1 4623933 16 36 true) (lf 1 4624630 16 44 false))
          (nd2 (lf 1 4625736 16 34 true) (lf 1 4626862 16 44 false))
          (nd2 (lf 1 4627599 16 36 true) (lf 1 4628541 16 36 false)))
        (nd4
          (nd2 (lf 1 4629504 16 36 true) (lf 1 4630364 16 38 false))
          (nd2 (lf 1 4631327 16 34 true) (lf 1 4632617 16 32 false))
          (nd2 (lf 1 4633907 16 36 true) (lf 1 4634685 16 40 false))
          (nd2 (lf 1 4635505 16 38 true) (lf 1 4636324 16 40 false)))
        (nd4
          (nd2 (lf 1 4637245 16 36 true) (lf 1 4638269 16 36 false))
          (nd2 (lf 1 4639355 16 34 true) (lf 1 4640236 16 40 false))
          (nd2 (lf 1 4641321 16 32 true) (lf 1 4642488 16 36 false))
          (nd2 (lf 1 4643369 16 36 true) (lf 1 4644291 16 36 false))))
      (nd4
        (nd4
          (nd2 (lf 1 4645376 16 34 true) (lf 1 4646400 16 40 false))
          (nd2 (lf 1 4647096 16 40 true) (lf 1 4647834 16 38 false))
          (nd2 (lf 1 4648837 16 34 true) (lf 1 4650148 16 32 false))
          (nd2 (lf 1 4651377 16 38 true) (lf 1 4652216 16 36 false)))
        (nd4
          (nd2 (lf 1 4653240 16 36 true) (lf 1 4654060 16 40 false))
          (nd2 (lf 1 4654858 16 36 true) (lf 1 4655944 16 34 false))
          (nd2 (lf 1 4656906 16 42 true) (lf 1 4657848 16 34 false))
          (nd2 (lf 1 4658872 16 36 true) (lf 1 4659773 16 36 false)))
        (nd4
          (nd2 (lf 1 4660900 16 34 true) (lf 1 4662108 16 34 false))
          (nd2 (lf 1 4663132 16 38 true) (lf 1 4663890 16 38 false))
          (nd2 (lf 1 4664627 16 40 true) (lf 1 4665631 16 36 false))
          (nd2 (lf 1 4666593 16 38 true) (lf 1 4667433 16 36 false)))
        (nd4
          (nd2 (lf 1 4668703 16 32 true) (lf 1 4669993 16 36 false))
          (nd2 (lf 1 4670771 16 38 true) (lf 1 4671631 16 36 false))
          (nd2 (lf 1 4672532 16 36 true) (lf 1 4673618 16 34 false))
          (nd2 (lf 1 4674662 16 38 true) (lf 1 4675441 16 38 false))))
      (nd4
        (nd4
          (nd2 (lf 1 4676321 16 36 true) (lf 1 4677202 16 36 false))
          (nd2 (lf 1 4678431 16 32 true) (lf 1 4679660 16 36 false))
          (nd2 (lf 1 4680602 16 36 true) (lf 1 4681564 16 38 false))
          (nd2 (lf 1 4682465 16 38 true) (lf 1 4683325 16 40 false)))
        (nd4
          (nd2 (lf 1 4683919 16 42 true) (lf 1 4685148 16 32 false))
          (nd2 (lf 1 4686316 16 38 true) (lf 1 4687217 16 34 false))
          (nd2 (lf 1 4688261 16 34 true) (lf 1 4689306 16 36 false))
          (nd2 (lf 1 4690268 16 36 true) (lf 1 4691231 16 36 false)))
        (nd4
          (nd2 (lf 1 4692193 16 38 true) (lf 1 4693115 16 36 false))
          (nd2 (lf 1 4694036 16 38 true) (lf 1 4694753 16 38 false))
          (nd2 (lf 1 4695757 16 34 true) (lf 1 4697027 16 32 false))
          (nd2 (lf 1 4698296 16 34 true) (lf 1 4699361 16 40 false)))
        (nd4
          (nd2 (lf 2 4699828 16 56 true) (lf 1 4700795 16 36 false))
          (nd2 (lf 1 4701819 16 36 true) (lf 1 4702822 16 36 false))
          (nd2 (lf 1 4703744 16 38 true) (lf 1 4704625 16 36 false))
          (nd2 (lf 1 4705792 16 34 true) (lf 1 4706857 16 38 false))))
      (nd4
        (nd4
          (nd2 (lf 1 4707717 16 36 true) (lf 1 4708864 16 34 false))
          (nd2 (lf 1 4710011 16 40 true) (lf 1 4710687 16 40 false))
          (nd2 (lf 1 4711547 16 38 true) (lf 1 4712387 16 38 false))
          (nd2 (lf 1 4713267 16 36 true) (lf 1 4714476 16 32 false)))
        (nd4
          (nd2 (lf 1 4715704 16 34 true) (lf 1 4716708 16 38 false))
          (nd2 (lf 1 4717629 16 36 true) (lf 1 4718572 16 40 false))
          (nd2 (lf 1 4719370 16 36 true) (lf 1 4720312 16 36 false))
          (nd2 (lf 1 4721398 16 34 true) (lf 1 4722422 16 40 false)))
        (nd4
          (nd2 (lf 1 4723139 16 38 true) (lf 1 4724019 16 36 false))
          (nd2 (lf 1 4725330 16 32 true) (lf 1 4726620 16 38 false))
          (nd2 (lf 1 4727398 16 38 true) (lf 1 4728320 16 36 false))
          (nd2 (lf 1 4729262 16 40 true) (lf 1 4729999 16 38 false)))
        (nd4
          (nd2 (lf 1 4730941 16 36 true) (lf 1 4731884 16 36 false))
          (nd2 (lf 1 4733030 16 34 true) (lf 1 4734218 16 34 false))
          (nd2 (lf 1 4735201 16 36 true) (lf 1 4736061 16 38 false))
          (nd2 (lf 1 4736942 16 36 true) (lf 1 4738048 16 34 false)))))
    (nd2
      (nd4
        (nd2 (lf 1 4739154 16 40 true) (lf 1 4739809 16 42 false))
        (nd2 (lf 1 4740608 16 38 true) (lf 1 4741714 16 34 false))
        (nd2 (lf 1 4742656 16 38 true) (lf 1 4743844 16 32 false))
        (nd2 (lf 1 4745114 16 36 true) (lf 1 4746015 16 36 false)))
      (nd4
        (nd2 (lf 1 4746916 16 40 true) (lf 1 4747489 16 44 false))
        (nd2 (lf 1 4748513 16 36 true) (lf 1 4749578 16 36 false))
        (nd2 (lf 1 4750582 16 36 true) (lf 1 4751524 16 36 false))
        (lf 1 4752568 16 34 true)))

private theorem certTree5c_ok :
    checkCertTree certTree5c = some (4614021, true, 4752568, true, 142) := by
  decide

private def certTree5d : CertTree :=
  nd2
    (nd4
      (nd4
        (nd4
          (nd2 (lf 1 4753613 16 36 false) (lf 1 4754637 16 36 true))
          (nd2 (lf 1 4755661 16 36 false) (lf 1 4756541 16 38 true))
          (nd2 (lf 1 4757504 16 36 false) (lf 1 4758446 16 44 true))
          (nd2 (lf 1 4759204 16 38 false) (lf 1 4759921 16 40 true)))
        (nd4
          (nd2 (lf 1 4761272 16 32 false) (lf 1 4762644 16 36 true))
          (nd2 (lf 1 4763505 16 40 false) (lf 1 4764303 16 36 true))
          (nd2 (lf 1 4765266 16 36 false) (lf 1 4766208 16 38 true))
          (nd2 (lf 1 4767089 16 38 false) (lf 1 4768092 16 36 true)))
        (nd4
          (nd2 (lf 1 4769116 16 36 false) (lf 1 4769915 16 38 true))
          (nd2 (lf 1 4771021 16 34 false) (lf 1 4772086 16 36 true))
          (nd2 (lf 1 4773151 16 34 false) (lf 1 4774339 16 38 true))
          (nd2 (lf 1 4775137 16 40 false) (lf 1 4775875 16 38 true)))
        (nd4
          (nd2 (lf 1 4776714 16 38 false) (lf 1 4777656 16 36 true))
          (nd2 (lf 1 4778762 16 34 false) (lf 1 4779766 16 36 true))
          (nd2 (lf 1 4780913 16 32 false) (lf 1 4782141 16 40 true))
          (nd2 (lf 1 4782797 16 40 false) (lf 1 4783616 16 38 true))))
      (nd4
        (nd4
          (nd2 (lf 1 4784722 16 34 false) (lf 1 4785828 16 38 true))
          (nd2 (lf 1 4786627 16 40 false) (lf 1 4787466 16 38 true))
          (nd2 (lf 1 4788285 16 38 false) (lf 1 4789473 16 32 true))
          (nd2 (lf 1 4790723 16 34 false) (lf 1 4791808 16 36 true)))
        (nd4
          (nd2 (lf 1 4792668 16 40 false) (lf 1 4793487 16 38 true))
          (nd2 (lf 1 4794450 16 38 false) (lf 1 4795228 16 42 true))
          (nd2 (lf 1 4796129 16 36 false) (lf 1 4797256 16 34 true))
          (nd2 (lf 1 4798423 16 34 false) (lf 1 4799365 16 40 true)))
        (nd4
          (nd2 (lf 1 4800246 16 36 false) (lf 1 4801372 16 34 true))
          (nd2 (lf 1 4802376 16 38 false) (lf 1 4803277 16 36 true))
          (nd2 (lf 1 4804178 16 40 false) (lf 1 4805018 16 38 true))
          (nd2 (lf 1 4806001 16 36 false) (lf 1 4806717 16 46 true)))
        (nd4
          (nd2 (lf 1 4807967 16 32 false) (lf 1 4809298 16 34 true))
          (nd2 (lf 1 4810301 16 40 false) (lf 1 4811100 16 36 true))
          (nd2 (lf 1 4811981 16 40 false) (lf 1 4812677 16 40 true))
          (nd2 (lf 1 4813824 16 34 false) (lf 1 4814971 16 40 true))))
      (nd4
        (nd4
          (nd2 (lf 1 4815626 16 40 false) (lf 1 4816650 16 34 true))
          (nd2 (lf 1 4817818 16 34 false) (lf 1 4818883 16 36 true))
          (nd2 (lf 1 4819804 16 38 false) (lf 1 4820828 16 34 true))
          (nd2 (lf 1 4821934 16 38 false) (lf 1 4822671 16 42 true)))
        (nd4
          (nd2 (lf 1 4823327 16 40 false) (lf 1 4824289 16 36 true))
          (nd2 (lf 1 4825375 16 34 false) (lf 1 4826583 16 34 true))
          (nd2 (lf 1 4827730 16 36 false) (lf 1 4828631 16 36 true))
          (nd2 (lf 1 4829491 16 38 false) (lf 1 4830413 16 36 true)))
        (nd4
          (nd2 (lf 1 4831375 16 38 false) (lf 1 4832317 16 36 true))
          (nd2 (lf 1 4833280 16 38 false) (lf 1 4834243 16 36 true))
          (nd2 (lf 1 4835082 16 40 false) (lf 1 4836065 16 34 true))
          (nd2 (lf 1 4837356 16 32 false) (lf 1 4838625 16 40 true)))
        (nd4
          (nd2 (lf 1 4839301 16 40 false) (lf 1 4840079 16 40 true))
          (nd2 (lf 1 4841042 16 36 false) (lf 1 4841964 16 40 true))
          (nd2 (lf 1 4842783 16 36 false) (lf 1 4843889 16 34 true))
          (nd2 (lf 1 4845036 16 34 false) (lf 1 4846121 16 36 true))))
      (nd4
        (nd4
          (nd2 (lf 1 4847104 16 38 false) (lf 1 4847841 16 38 true))
          (nd2 (lf 1 4848927 16 34 false) (lf 1 4849971 16 40 true))
          (nd2 (lf 1 4850852 16 36 false) (lf 1 4851794 16 40 true))
          (nd2 (lf 1 4852367 16 44 false) (lf 1 4853494 16 34 true)))
        (nd4
          (nd2 (lf 1 4854764 16 34 false) (lf 1 4855849 16 36 true))
          (nd2 (lf 1 4856832 16 36 false) (lf 1 4857876 16 40 true))
          (nd2 (lf 1 4858593 16 42 false) (lf 1 4859372 16 38 true))
          (nd2 (lf 1 4860314 16 36 false) (lf 1 4861460 16 34 true)))
        (nd4
          (nd2 (lf 1 4862484 16 42 false) (lf 1 4863283 16 36 true))
          (nd2 (lf 1 4864430 16 34 false) (lf 1 4865475 16 40 true))
          (nd2 (lf 1 4866437 16 34 false) (lf 1 4867543 16 38 true))
          (nd2 (lf 1 4868362 16 40 false) (lf 1 4869222 16 38 true)))
        (nd4
          (nd2 (lf 1 4870124 16 38 false) (lf 1 4870984 16 38 true))
          (nd2 (lf 1 4871823 16 36 false) (lf 1 4873175 16 32 true))
          (nd2 (lf 1 4874547 16 44 false) (lf 1 4875244 16 38 true))
          (nd2 (lf 1 4876042 16 42 false) (lf 1 4876943 16 36 true)))))
    (nd2
      (nd4
        (nd2 (lf 1 4878008 16 36 false) (lf 1 4878971 16 38 true))
        (nd2 (lf 1 4879790 16 38 false) (lf 1 4880773 16 36 true))
        (nd2 (lf 1 4881797 16 36 false) (lf 1 4882760 16 36 true))
        (nd2 (lf 1 4883907 16 34 false) (lf 1 4885053 16 38 true)))
      (nd4
        (nd2 (lf 1 4885934 16 36 false) (lf 1 4886876 16 40 true))
        (nd2 (lf 1 4887613 16 40 false) (lf 1 4888351 16 40 true))
        (nd2 (lf 1 4889416 16 34 false) (lf 1 4890542 16 34 true))
        (nd2 (lf 1 4891648 16 34 false) (lf 1 4892672 16 36 true))))

private theorem certTree5d_ok :
    checkCertTree certTree5d = some (4753613, false, 4892672, true, 143) := by
  decide

/-- Block 5 yields 573 distinct critical-line zeros of `hardyZ` strictly inside
`(4331622 / 1024, 4892672 / 1024)`. -/
theorem zetaCert5_zeros :
    4331622 ≤ 4892672 ∧
      (if false then 0 < hardyZ (((4331622 : ℕ) : ℝ) / 1024)
        else hardyZ (((4331622 : ℕ) : ℝ) / 1024) < 0) ∧
      (if true then 0 < hardyZ (((4892672 : ℕ) : ℝ) / 1024)
        else hardyZ (((4892672 : ℕ) : ℝ) / 1024) < 0) ∧
      ∃ Z : Finset ℝ, Z.card = 573 ∧
        ∀ t ∈ Z, ((4331622 : ℕ) : ℝ) / 1024 < t ∧
          t < ((4892672 : ℕ) : ℝ) / 1024 ∧ hardyZ t = 0 := by
  have ha := certTree_zeros certTree5a certTree5a_ok
  have hb := certTree_zeros certTree5b certTree5b_ok
  have hc := certTree_zeros certTree5c certTree5c_ok
  have hd := certTree_zeros certTree5d certTree5d_ok
  have hab := stitch_cert_zeros (by omega) (by decide) ha hb
  have hcd := stitch_cert_zeros (by omega) (by decide) hc hd
  simpa only [Nat.reduceAdd] using stitch_cert_zeros (by omega) (by decide) hab hcd

end ExplicitPrimeAbundancy
