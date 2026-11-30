# RRT-07 — مراجعة الأسبقية الموجهة: فضاء اللوغاريتمات وفضاءات الاختبار
30/11/2026. الأساس d3447c4352ef4d2b0e1d47b922b42aa34ec02e9d. تنفيذ البرنامج المعتمد PROGRAM.md. الحالة: مراجعة أولية منجزة، الأسبقية غير محسومة؛ لا ادعاء استقصاء الأدبيات بالكامل.
## السؤال والتداخل
هل عائق الاختبار المنتهي المقترح في RRT-08 وصيغته بالرتبة القصوى معروفان؟ مراجعة RRT-02–06 والميثاق وبطاقة الاستئناف، وبروتوكول منع التكرار. نعتمد الإحالات السابقة R49 وXP-01–03 (تعيين الخاصية وكفاية البيانات)، R101/R103 (مثبتات الحامل)، R105–109 (توليد الحوامل). لا نقل لحدود P03 في المونويدات المنتهية إلى نموذج لوغاريتمات حقيقي/مركب. لم نعد تدقيق المستودعات الأخرى أو كل الدراسات سطرًا بسطر.
## المصادر المفحوصة ومدى الفحص
1. Michel Waldschmidt, The Four Exponentials Problem and Schanuel’s Conjecture (2022), https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/FourExponentialsSchanuel.pdf — نص الصفحتين 5–6 من مسودة المؤلف وصورهما؛ Conjecture 2 وTheorem 3 وصيغة المصفوفة 2×3. يثبت الأصل الرياضي لـdim_Q V_t≤2؛ التكافؤ مع الأسيات الأربع معروف في الجوهر. لا سبق في إعادة صياغة الحد.
2. Waldschmidt, Linear independence of logarithms of algebraic numbers, https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/LIL.pdf — مقتطف الفصل 13 قبل Theorem 13.1: نتيجة Emsalem في بعد تقاطع فضاء اللوغاريتمات مع مستوٍ فائق، والحالة d=2 هي الأسيات الست. لم نقرأ كامل الفصل أو الكتاب؛ دليل قوي على أن الرتبة/التقاطع في RRT-03 معروفان.
3. Further Variations on the Six Exponentials Theorem (2005), https://hrj.episciences.org/86 — الملخص وبيانات النشر، نتائج أدق للمحددات. لم نفحص متن البرهان كاملا؛ لا ادعاء أن هذه النتائج تستلزم عائقنا أو لا تستلزمه.
4. Ranks of matrices of logarithms of algebraic numbers I: the theorems of Baker and Waldschmidt–Masser, https://arxiv.org/abs/2303.02037 — المقدمة، Theorems 1.1/1.2/1.5، بنية القسمين 4–5. المصفوفات ذات المعاملات اللوغاريتمية، الرتبة البنيوية والحدود المعروفة؛ لا نخلط الرتبة فوق C للمصفوفة مع رتبة تطبيق Q-خطي إلى C/L.
5. Ranks of matrices of logarithms of algebraic numbers II: The matrix coefficient conjecture, https://www.sciencedirect.com/science/article/pii/S0001870825006516 — نتيجة البحث والملخص فقط؛ صلة بالمحددات والحدسيات، يلزم قراءة المتن لاحقا.
6. Clément de Seguins Pazzis, Local linear dependence seen through duality II, https://www.sciencedirect.com/science/article/pii/S002437951400545X — نتيجة البحث تشير إلى Flanders–Atkinson lemma وفضاءات الرتبة المحدودة؛ لم نقرأ المتن كاملا. Atkinson, Primitive spaces of matrices of bounded rank, https://www.cambridge.org/core/journals/journal-of-the-australian-mathematical-society/article/primitive-spaces-of-matrices-of-bounded-rank/A2F2D9825F53DD6601C3A15DEFED391E — الملخص/نتيجة البحث. حجة الرتبة القصوى تقنية معيارية من هذا الإطار، لا ابتكار لها. قدمنا برهانًا ذاتيًا بدل افتراض نص لم يُقرأ.
7. Schneider method, Encyclopedia of Mathematics, https://encyclopediaofmath.org/wiki/Schneider_method — نتيجة البحث تصرح بصيغة لوغاريتم غير صفري لعدد جبري، والأس الجبري غير النسبي؛ يدعم شرط RRT-02.
## مصفوفة الأسبقية
| الموضوع | الحكم |
|---|---|
| L فضاء Q-خطي، جبرية النسب واستقلال اللوغاريتمات | معروف |
| حد dim V_t≤2 وتكافؤ الحد 1 مع الأسيات الأربع | إعادة صياغة مباشرة معروفة الجوهر |
| E_a⊆E_b iff ln b/ln a∈Q* | استنتاج من حد الأسيات الست؛ لم نجد إحالة مطابقة في المقاطع المفحوصة؛ لا سبق مثبت |
| تحويل Möbius لـV_t | هوية جبرية معيارية قابلة للإثبات؛ لا سبق مثبت ولا ضرورة لتسجيلها اكتشافًا |
| حجة الرتبة القصوى Ker A→Im A | أداة خطية معروفة من نظرية فضاءات المصفوفات محدودة الرتبة |
| فصل جسر خارجي عن كل جسور W المنتهي، مع حد بعد فضاء المرشحين | لم نجد تصريحًا مطابقًا في المقاطع المفحوصة؛ مرشح تطبيقي مستقل في إطار RRT، لا دعوى أسبقية عالمية |
| عدم إمكان تعيين الرتبة الصفرية باستعلامات التوافق المنتهية | مسألة معلوماتية محددة بالنموذج؛ معيار عدم التعيين معروف، التطبيق يحتاج برهانًا خاصًا |
## القرار
نستعمل الأسيات الست كمدخل كلاسيكي. نتقدم في RRT-08 لتدقيق العائق والحد المنتهي؛ لا نؤخر البرهان الرياضي إلى حين إثبات الأسبقية. نحتفظ بتحقيق الأسبقية مفتوحًا، ونوسع البحث لاحقًا إلى bounded-rank operator spaces / locally linearly dependent spaces / intersections of logarithm spaces / generic multiplication maps. تعذر فتح صفحة DOI 10.1007/s00029-026-01137-x مباشرة في إحدى المحاولات؛ ظهرت مقتطفات صفحة Springer، فلا نعتمد على متنها. ليست هناك حاجة ملحة الآن لنسخة من مصدر مدفوع لإكمال البرهان الذاتي؛ إذا تعذر تدقيق أسبقية محددة يطلب المصدر من المؤسس. لا ادعاء تحقق صوري.

## تحديث Audit-01
[سجل المراجعة](AUDIT_AFTER_RRT10.md): عبارة «جبرية النسب» في المصفوفة تعني تصنيف نسب اللوغاريتمات (نسبي أو متسامٍ)، لا أنها جميعها جبرية. لا أسبقية مثبتة لـRRT-08. نتائج Mahler الأسبق والأعم موثقة في §4 من Audit-01، ولا ينبغي استعمالها أساسًا لادعاء أسبقية RRT-10.
