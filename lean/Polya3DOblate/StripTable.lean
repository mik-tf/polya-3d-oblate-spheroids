/-
  Polya3DOblate/StripTable.lean
  GENERATED from the 28 certified A100 region certificates
  (P1, P2, P3, S1..S24, S26)
  and the digest table sha256_a100_certs.json. Do not edit by hand.
  Each row records the exact rational tightest margin of the certified
  inequality N_ub < C K0^3, the content hash, the file hash, the cell and
  rectangle counts and the k window [klo, khi] (in units of 10^-9).
  `RegionCert.ok` checks, by kernel evaluation:
    margin > 0 and margin ≥ 1/1000,
    the certified k window starts at or below the seam floor sqrt(lam_floor),
    the certified k window reaches the Pass 17 tail radius R_tail,
    both hashes are 64 hex digits, and gamma_lo < gamma_hi.
-/

namespace Polya3DOblate

structure RegionCert where
  name : String
  gLoNum : Nat
  gLoDen : Nat
  gHiNum : Nat
  gHiDen : Nat
  marginNum : Nat
  marginDen : Nat
  contentSha : String
  fileSha : String
  rects : Nat
  cells : Nat
  kloE9 : Nat
  khiE9 : Nat
  seamKloE9 : Nat
  tailE9 : Nat

def isHex64 (s : String) : Bool :=
  s.length == 64 && s.toList.all (fun c => ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f'))

def RegionCert.ok (c : RegionCert) : Bool :=
  decide (0 < c.marginNum) && decide (c.marginDen ≤ c.marginNum * 1000) &&
  decide (c.kloE9 ≤ c.seamKloE9) && decide (c.tailE9 ≤ c.khiE9) &&
  isHex64 c.contentSha && isHex64 c.fileSha &&
  decide (0 < c.gLoDen) && decide (0 < c.gHiDen) &&
  decide (c.gLoNum * c.gHiDen < c.gHiNum * c.gLoDen) &&
  decide (0 < c.rects) && decide (0 < c.cells)

def certifiedRegions : List RegionCert := [
  { name := "P1", gLoNum := 1, gLoDen := 50, gHiNum := 9, gHiDen := 200,
    marginNum := 6542850608906018172890160204847111015826986720395108474169,
    marginDen := 157545852438471798836597446609918600314020867948150634765625,
    contentSha := "ce131bbe86e6ffa0e21594a7f8fa792dc2e934684ad973d17f84aa36b198b829",
    fileSha := "393d2eef353fbaa032d727549eb6508347e997f1b1a6099d615bb5f6dd382936",
    rects := 1825, cells := 63, kloE9 := 52430527615, khiE9 := 334416604665, seamKloE9 := 52430580045, tailE9 := 334416270248 },
  { name := "P2", gLoNum := 9, gLoDen := 200, gHiNum := 13, gHiDen := 200,
    marginNum := 4576719148511105358020955356748386283616203424852767197,
    marginDen := 93581693930949417888771688499267050715220355987548828125,
    contentSha := "ae78689756fc75d656acdaafa020078cfb054c5ef832acbcb8fcddaa16ce32bc",
    fileSha := "aceda8101ee609c0ed403abcbf0b5cd64f349f57079aaf0f6faf35b6c7688823",
    rects := 796, cells := 31, kloE9 := 30303743555, khiE9 := 223564968060, seamKloE9 := 30303773859, tailE9 := 223564744495 },
  { name := "P3", gLoNum := 13, gLoDen := 200, gHiNum := 2, gHiDen := 25,
    marginNum := 4349715682195967908897647907471015193069751034898829721,
    marginDen := 112553972354110628715111600989907171841013431549072265625,
    contentSha := "b03921206e13c7728caa7f665d80caaf4a154432788e474bcb52c55c3d4122dc",
    fileSha := "b9bf1276f07cf709329ce3b2c7dcd70b07b5a8ebb4f307b3fa571d9c9ee2a68f",
    rects := 778, cells := 21, kloE9 := 21544325355, khiE9 := 247429524881, seamKloE9 := 21544346900, tailE9 := 247429277452 },
  { name := "S1", gLoNum := 2, gLoDen := 25, gHiNum := 1, gHiDen := 10,
    marginNum := 1080807430656345899171644876156957003019886886361784616231,
    marginDen := 69646417745875786593792715269000718271507881832122802734375,
    contentSha := "cdb007212d9271f50921611fdece8399ce7335a4b510f2501c3084d35f21a1a1",
    fileSha := "53eec6d0d2e2ea3321c1eda35cbd27d6465d3f053df22fba132d08ae5f8eaa9a",
    rects := 4907, cells := 63, kloE9 := 16179100448, khiE9 := 510000510000, seamKloE9 := 16179116627, tailE9 := 510000000000 },
  { name := "S2", gLoNum := 1, gLoDen := 10, gHiNum := 3, gHiDen := 25,
    marginNum := 26882995469258567408665150922369348221211272042670008901,
    marginDen := 2093623334753265607751896998209276607831918574981689453125,
    contentSha := "8e59a0f9d4a5db5a9e5a23dd165954485217d90b7ff79e7a3ebc240adcd526ef",
    fileSha := "81f0ba16fd1028ebcf1ea033f8e5587e2bb85a957951526f3fa8a9f0583fcf09",
    rects := 5891, cells := 63, kloE9 := 14327383110, khiE9 := 543000543000, seamKloE9 := 14327397438, tailE9 := 543000000000 },
  { name := "S3", gLoNum := 3, gLoDen := 25, gHiNum := 3, gHiDen := 20,
    marginNum := 1232909069962669716691165403269818361058051042362454062633,
    marginDen := 132874239076600946914391737763228360008862743766021728515625,
    contentSha := "abaa0ef7007fb298a8dd18d6441d697bff306cc2a119c5e9c14496b45072c84a",
    fileSha := "eaa50038fa4f95295b13b69114e27af521e62736e8fa8174ef6e4159248c8f47",
    rects := 13313, cells := 127, kloE9 := 12346964476, khiE9 := 634000634000, seamKloE9 := 12346976823, tailE9 := 634000000000 },
  { name := "S4", gLoNum := 3, gLoDen := 20, gHiNum := 1, gHiDen := 5,
    marginNum := 111949999914981700457324316879604822217075864132165701,
    marginDen := 18813606669136815210736823288442513902888184356689453125,
    contentSha := "91a12c9c5d6c7189e477a9f0b1bc094347e6a77afcacaf86b0d3a6ef41006240",
    fileSha := "21b4758d337a756fd4cdc35a55c58d42da7a7e36a50f86af0f32f5882257b433",
    rects := 39333, cells := 255, kloE9 := 10192194611, khiE9 := 793000793000, seamKloE9 := 10192204803, tailE9 := 793000000000 },
  { name := "S5", gLoNum := 1, gLoDen := 5, gHiNum := 1, gHiDen := 4,
    marginNum := 599399753504254998022317063405332627993826116895099713,
    marginDen := 123975123745835744134836130390163129454182324371337890625,
    contentSha := "8a52e1912bf73184670eeba189c175c895456d75658fe9e22d27cb29890f2b87",
    fileSha := "b2aa81077ccff69645ac0e06fece99e0def6a1552d95773f456e7440ca8314f4",
    rects := 49320, cells := 255, kloE9 := 8783367055, khiE9 := 848000848000, seamKloE9 := 8783375838, tailE9 := 848000000000 },
  { name := "S6", gLoNum := 1, gLoDen := 4, gHiNum := 3, gHiDen := 10,
    marginNum := 23222143095291723499329684677949355367690797251655094951,
    marginDen := 5788163404986311463639490950805172706422078609466552734375,
    contentSha := "178cd9e07be096020f97a3944a3f7ad2dd2c693d81be968b1b6aef95acf056d2",
    fileSha := "088bf3e543d612fade1787c8d37946f23f6e0b955ae1d649adaa8564cf865081",
    rects := 58767, cells := 255, kloE9 := 7778100223, khiE9 := 893000893000, seamKloE9 := 7778108001, tailE9 := 893000000000 },
  { name := "S7", gLoNum := 3, gLoDen := 10, gHiNum := 7, gHiDen := 20,
    marginNum := 36062121912855699373569916235544207104305995729780297697,
    marginDen := 10635554610157866870036058117518547453332009067535400390625,
    contentSha := "2a47c8d2bb5a31086ecf99b87796dd30bff7bc79cdfc9954fea0eca74324d91e",
    fileSha := "75978d84703f49dd0fc6ca821d19986f8e4e542d6478bd72827eecabf7ff7bca",
    rects := 77547, cells := 255, kloE9 := 7018468285, khiE9 := 935000935000, seamKloE9 := 7018475303, tailE9 := 935000000000 },
  { name := "S8", gLoNum := 7, gLoDen := 20, gHiNum := 2, gHiDen := 5,
    marginNum := 1376108002288964323137254023342953756906117572597003301517,
    marginDen := 470818002433835303691598878478036861917954934601593017578125,
    contentSha := "7bedb6fccb2d419609a03b9ab05aa84ffd88a0b174b71dd3ebb41c2ebc329fdb",
    fileSha := "a2f45ea633e1f988c41da21a5fc5c43aba6c04cb8d2625e6a37ab71cb13e77ce",
    rects := 84745, cells := 255, kloE9 := 6420680267, khiE9 := 968000968000, seamKloE9 := 6420686688, tailE9 := 968000000000 },
  { name := "S9", gLoNum := 2, gLoDen := 5, gHiNum := 9, gHiDen := 20,
    marginNum := 48243329182744181561457097226290090157373515623748464617,
    marginDen := 18859461509477802691068073883665952457643765396881103515625,
    contentSha := "5f5b96ea618c7bcea859f2315156af1f23b2186c1a3b1bd33199ba0bf34860f1",
    fileSha := "ddf874733880558f22800004ce3c0b01bc8b409220d09ab52f1b26739dace07c",
    rects := 105249, cells := 255, kloE9 := 5935801403, khiE9 := 993000993000, seamKloE9 := 5935807339, tailE9 := 993000000000 },
  { name := "S10", gLoNum := 9, gLoDen := 20, gHiNum := 1, gHiDen := 2,
    marginNum := 18894163878866258002117401726746918532222274035870522803,
    marginDen := 8327879292018356748048237080137850889432131658172607421875,
    contentSha := "0f97c8544b27f874806a5a8049f49929cc1a49f28af41b166d2af772ee68c005",
    fileSha := "f54cf8a44f97c17603c52eaea17ef318d0502b36095c98f11cd9b6d3c4e273fc",
    rects := 117290, cells := 255, kloE9 := 5533174521, khiE9 := 1009001009000, seamKloE9 := 5533180054, tailE9 := 1009000000000 },
  { name := "S11", gLoNum := 1, gLoDen := 2, gHiNum := 11, gHiDen := 20,
    marginNum := 1115755457057136583668821375177076030233647412428887860573,
    marginDen := 547777451620816590009156661095235727953096051117706298828125,
    contentSha := "0dca0c8a74b0bd9ab8def2544df346d2e84c60640e9209d51782e60f225d1ffb",
    fileSha := "cd92ccab1eb5a3c82be27e7a83c61579c77985dac6d25536ba5983b7b4894710",
    rects := 127956, cells := 255, kloE9 := 5192532757, khiE9 := 1018001018000, seamKloE9 := 5192537950, tailE9 := 1018000000000 },
  { name := "S12", gLoNum := 11, gLoDen := 20, gHiNum := 3, gHiDen := 5,
    marginNum := 689458682644750898376709887399280200829720453454341,
    marginDen := 374650850369041210113773418300782008947315216064453125,
    contentSha := "53e2e165567243515280c5865aed9041de9a6feb26dc31a5ca80fa731fa029bf",
    fileSha := "9e33215814c5408c4f4de14e812e7ae7aad5d598e2cd04ec75e656b42f8cda2b",
    rects := 147804, cells := 255, kloE9 := 4899896099, khiE9 := 1021001021000, seamKloE9 := 4899900999, tailE9 := 1021000000000 },
  { name := "S13", gLoNum := 3, gLoDen := 5, gHiNum := 13, gHiDen := 20,
    marginNum := 102001343779419122702447793070043234787494410018545629827,
    marginDen := 60448893283390116494182130370379753748650779814910888671875,
    contentSha := "9630b93472a298bcea358fe826d7e42fd68c0e33f25e601474e64cba8bed36a8",
    fileSha := "7082e73792cdb38e8bfb152ea13636b409efe1bf31b684bd4f73cf450c207d6f",
    rects := 166716, cells := 255, kloE9 := 4645282533, khiE9 := 1016001016000, seamKloE9 := 4645287178, tailE9 := 1016000000000 },
  { name := "S14", gLoNum := 13, gLoDen := 20, gHiNum := 7, gHiDen := 10,
    marginNum := 91228397006614676396726705390991765732261643844343070183,
    marginDen := 58771655236701316351339602183540527644107313423919677734375,
    contentSha := "fe9278ed81fd8036ec1b8659753670b4689ed84f39a71d65632f431fb14bd688",
    fileSha := "de11e2adc3bc06025b9cbfc62b738634fb8bf170da3546fc27bb492bda3e7a7a",
    rects := 183917, cells := 255, kloE9 := 4421357965, khiE9 := 1006001006000, seamKloE9 := 4421362386, tailE9 := 1006000000000 },
  { name := "S15", gLoNum := 7, gLoDen := 10, gHiNum := 3, gHiDen := 4,
    marginNum := 84214276626986486292325030485041013170992552418832145487,
    marginDen := 59264115425727371683861039423288982873856253127288818359375,
    contentSha := "8d3c311a4d76822cf97b2cb7628fece50a96c5ed20c93ceb23d108d16805c25c",
    fileSha := "7ed75b9efca46d5f81b273f09489e6cbfcd814acc0da01c9f8ff73610fb18a02",
    rects := 194046, cells := 255, kloE9 := 4222602453, khiE9 := 1009001009000, seamKloE9 := 4222606676, tailE9 := 1009000000000 },
  { name := "S16", gLoNum := 3, gLoDen := 4, gHiNum := 4, gHiDen := 5,
    marginNum := 74952907864954073103586747187097204053932980312490285093,
    marginDen := 56148643849001337476278769910292080566022967554473876953125,
    contentSha := "d9d20357f302e528a53fa1ce982e38a75986402ad97411603bc9a5f1a42d4d41",
    fileSha := "b0788efaadf235e7010aac942b6e6444b60d3da73465bf46c4d10a6b33c890c7",
    rects := 197942, cells := 255, kloE9 := 4044775112, khiE9 := 991000991000, seamKloE9 := 4044779156, tailE9 := 991000000000 },
  { name := "S17", gLoNum := 4, gLoDen := 5, gHiNum := 17, gHiDen := 20,
    marginNum := 5744183612554995732514626022058188523412086458270749,
    marginDen := 4641773992608392424204920456021542785979193878173828125,
    contentSha := "b6b1b96754ab475a4c1b03f51b1d12d4f163a3845ac96e615ab5667f0850a113",
    fileSha := "0e90f04d4cab166ead8012b01c367f830fb0b2ddd2f09f92423e153a275f8e3d",
    rects := 222782, cells := 255, kloE9 := 3884559287, khiE9 := 996000996000, seamKloE9 := 3884563172, tailE9 := 996000000000 },
  { name := "S18", gLoNum := 17, gLoDen := 20, gHiNum := 9, gHiDen := 10,
    marginNum := 67920118244952853968042087729553216094408609236721832961,
    marginDen := 55252827205557119898562496171735356692317982041168212890625,
    contentSha := "b219d1d35ec9fe64ffa14ef2276c75a36bb0810ad0b0e96211094d3d62226020",
    fileSha := "5f19f5daf8f26c87d0ac012368e56bc299e14cef267c27ce3b9af54ef7a15af7",
    rects := 218448, cells := 255, kloE9 := 3739320568, khiE9 := 948000948000, seamKloE9 := 3739324307, tailE9 := 948000000000 },
  { name := "S19", gLoNum := 9, gLoDen := 10, gHiNum := 22913, gHiDen := 25000,
    marginNum := 1796584856940818801248446510490687321234654008504714489,
    marginDen := 963795891882499156928607809151239473719973875885009765625,
    contentSha := "cd55fa3fe4255babf44502163a987955f65a3f4c5fedd591713fa37adccec515",
    fileSha := "c8311f62f73f44a844a304365a37e8696c0b2542033e2a26078bb549ddb76d15",
    rects := 28897, cells := 31, kloE9 := 3694251063, khiE9 := 631000631000, seamKloE9 := 3694254758, tailE9 := 631000000000 },
  { name := "S20", gLoNum := 22913, gLoDen := 25000, gHiNum := 23, gHiDen := 25,
    marginNum := 6367329157391677982994689364858783347817392986006334449,
    marginDen := 2822964683181857154411396803350452737668842819976806640625,
    contentSha := "046d9fd28fc12d8a59ba3b880a56f10bb2e566130471011d612e9fb6f43de529",
    fileSha := "bc9f0557dc258c23f30ae14c58e951c2005ddbd013a620e544ba8ec2cd58bbcb",
    rects := 4581, cells := 7, kloE9 := 31407515456, khiE9 := 528000528000, seamKloE9 := 31407546863, tailE9 := 528000000000 },
  { name := "S21", gLoNum := 23, gLoDen := 25, gHiNum := 47, gHiDen := 50,
    marginNum := 216897451189598263604225426339663891002679923382806149353,
    marginDen := 112008475314538410690594385280349646303824613248443603515625,
    contentSha := "4f64dc3ea8b9acdffb71b132dc4a468df01a1c178f72f57815d1595fd7305c5e",
    fileSha := "458149cf938e757b58d2e083e1117c1b522e348dafd66a17b52aa6e0be8b2528",
    rects := 35194, cells := 63, kloE9 := 31407515456, khiE9 := 600000600000, seamKloE9 := 31407546863, tailE9 := 600000000000 },
  { name := "S22", gLoNum := 47, gLoDen := 50, gHiNum := 24, gHiDen := 25,
    marginNum := 176935555130852258440668893413684611890988446274747694391,
    marginDen := 83186726986783114452448525137210626317753736678314208984375,
    contentSha := "ad633f604b1d7f97df9ae6f1ad29440973d874febcd4f1157ba97bf81fe7d989",
    fileSha := "fe992a7dcbc8ddac65d2b7cd6f8f1319b4c3a96152bb9b03d038ac94706206a1",
    rects := 24709, cells := 31, kloE9 := 39925628509, khiE9 := 543000543000, seamKloE9 := 39925668435, tailE9 := 543000000000 },
  { name := "S23", gLoNum := 24, gLoDen := 25, gHiNum := 49, gHiDen := 50,
    marginNum := 3916518086556861410994994441246922591402988827084711,
    marginDen := 1636731998205319565832755970577138958138179779052734375,
    contentSha := "98c28b840293c74c25ce656d0c0e623ab2da8a20156af805fe76880da9a6c5aa",
    fileSha := "34e2d6b732d5b74de29e0905baddb7b957a4b788101f551172be398a882b86da",
    rects := 19720, cells := 31, kloE9 := 61804250342, khiE9 := 488000488000, seamKloE9 := 61804312147, tailE9 := 488000000000 },
  { name := "S24", gLoNum := 49, gLoDen := 50, gHiNum := 99, gHiDen := 100,
    marginNum := 1658349698217794283749894482127175518420798658889675369081,
    marginDen := 272113864290212054991448955116360786698847901590728759765625,
    contentSha := "62b3cf65cd6bf5fad8d80bf858b65f43e61b9b947946de5c966f43168d56e9d2",
    fileSha := "522764ce12bd91f2959beb0aa23d1d6776e680dadfdf1fd00832707b64d7c919",
    rects := 880, cells := 7, kloE9 := 146192459639, khiE9 := 206000206000, seamKloE9 := 146192605832, tailE9 := 206000000000 },
  { name := "S26", gLoNum := 199, gLoDen := 200, gHiNum := 1, gHiDen := 1,
    marginNum := 187835458081014206511214884581008270324332869595613187353,
    marginDen := 41572186929405389075644881465800648414843052005767822265625,
    contentSha := "6a84c27b798cbaca6bdac46f279f05ec2ed43ed5cb940907156f4059a0267666",
    fileSha := "9ca559f6bf8cba3677fe6b8051a1b70e785b0c452ea8ebf76173c4b94f158329",
    rects := 276, cells := 7, kloE9 := 199681962766, khiE9 := 230000230000, seamKloE9 := 199682162448, tailE9 := 230000000000 }
]

theorem certified_count : certifiedRegions.length = 28 := by decide

/-- All 28 certified A100 regions pass every exact check. -/
theorem certified_28_ok : certifiedRegions.all RegionCert.ok = true := by decide +kernel

/-- Total certified rectangles over the 28 regions. -/
theorem certified_rects_total :
    (certifiedRegions.map RegionCert.rects).foldl (· + ·) 0 = 2133629 := by decide

end Polya3DOblate
